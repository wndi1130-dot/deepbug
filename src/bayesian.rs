//! Correlated-Error Bayesian Calibration & Shannon EVOI Verification Allocator (v4.0).
//!
//! Zero-unsafe, zero-dependency (`std`-only) mathematical fusion engine that combines:
//! - Heterogeneous LLM scout signals (DeepSeek, GLM, Gemini/Vertex, Ollama, Qwen, ...)
//! - Orthogonal deterministic formal proofs / negative-control discharges (`phi = 0.0`)
//!
//! Unlike naive majority voting or independent Naive Bayes (which double-counts correlated
//! LLM failures), this module uses **order-invariant Kish Effective Sample Size discounting**
//! grounded in empirically measured pairwise error correlation `phi(i, j)` in `[0, 1]`:
//!
//! ```text
//! w_i = 1 / (1 + sum_{j != i} max(0, phi_{i,j}))
//! logit(P(Bug | s)) = logit(pi_0) + sum_i w_i * ln( L_i(s_i) )
//! ```
//!
//! Finally, it computes the binary Shannon residual entropy `H_2(p)` to allocate expensive
//! Stage 3 adversarial falsification / Stage 4 execution verification strictly where
//! Expected Value of Information (EVOI) is positive (`EscalateFalsifier`), while directly
//! confirming high-certainty proofs (`AutoConfirm`) and pruning discharged noise (`AutoPruneFp`).

use std::collections::BTreeMap;

use crate::json;

/// Calibrated accuracy & error-correlation profile for a single detector lane
/// (either an LLM scout or a deterministic formal oracle).
#[derive(Debug, Clone)]
pub struct DetectorProfile {
    pub id: String,
    pub family: String,
    /// True Positive Rate `P(signal=1 | Bug)` clamped to `(0.001, 0.999)`.
    pub tpr: f64,
    /// False Positive Rate `P(signal=1 | Clean)` clamped to `(0.001, 0.999)`.
    pub fpr: f64,
    /// True if this lane is a deterministic formal prover / mathematical oracle (`phi = 0.0`).
    pub is_formal_oracle: bool,
}

/// NaN-safe clamp: returns `fallback` when `x` is NaN or infinite before clamping to `[lo, hi]`.
fn clamp_finite(x: f64, lo: f64, hi: f64, fallback: f64) -> f64 {
    if !x.is_finite() {
        return fallback.clamp(lo, hi);
    }
    x.clamp(lo, hi)
}

impl DetectorProfile {
    pub fn new(id: &str, family: &str, tpr: f64, fpr: f64, is_formal_oracle: bool) -> Self {
        Self {
            id: id.to_string(),
            family: family.to_string(),
            tpr: clamp_finite(tpr, 0.001, 0.999, 0.80),
            fpr: clamp_finite(fpr, 0.001, 0.999, 0.15),
            is_formal_oracle,
        }
    }

    /// Log-likelihood ratio `ln(P(s | Bug) / P(s | Clean))` for a binary observation.
    pub fn log_likelihood_ratio(&self, flagged: bool) -> f64 {
        if flagged {
            (self.tpr / self.fpr).ln()
        } else {
            ((1.0 - self.tpr) / (1.0 - self.fpr)).ln()
        }
    }
}

/// Empirically calibrated pairwise correlation matrix (`phi in [0.0, 1.0]`).
/// Formal oracles always have `phi = 0.0` against every other lane.
#[derive(Debug, Clone, Default)]
pub struct CorrelationMatrix {
    /// Symmetric map keyed by ordered `(family_a, family_b)` pairs.
    pairs: BTreeMap<(String, String), f64>,
    /// Default same-family correlation when two lanes share a model family.
    pub same_family_default: f64,
    /// Default cross-family LLM correlation when no empirical entry exists.
    pub cross_family_default: f64,
}

impl CorrelationMatrix {
    /// Default empirically calibrated matrix from DeepBugBench-24 multi-vendor trials:
    /// - `glm` <-> `deepseek`: `phi = 0.798`
    /// - `glm` <-> `gemini`: `phi = 0.588`
    /// - `deepseek` <-> `gemini`: `phi = 0.427`
    /// - `formal` <-> any lane: `phi = 0.000`
    pub fn empirical_default() -> Self {
        let mut m = Self {
            pairs: BTreeMap::new(),
            same_family_default: 0.85,
            cross_family_default: 0.55,
        };
        m.set("glm", "deepseek", 0.798);
        m.set("glm", "gemini", 0.588);
        m.set("deepseek", "gemini", 0.427);
        m.set("claude", "deepseek", 0.45);
        m.set("claude", "glm", 0.48);
        m.set("claude", "gemini", 0.44);
        m
    }

    pub fn set(&mut self, family_a: &str, family_b: &str, phi: f64) {
        let a = normalize_family(family_a);
        let b = normalize_family(family_b);
        let key = if a <= b { (a, b) } else { (b, a) };
        self.pairs.insert(key, clamp_finite(phi, 0.0, 0.99, 0.50));
    }

    pub fn phi(&self, a: &DetectorProfile, b: &DetectorProfile) -> f64 {
        if a.is_formal_oracle || b.is_formal_oracle {
            return 0.0;
        }
        let fa = normalize_family(&a.family);
        let fb = normalize_family(&b.family);
        let key = if fa <= fb {
            (fa.clone(), fb.clone())
        } else {
            (fb.clone(), fa.clone())
        };
        if let Some(&v) = self.pairs.get(&key) {
            return v;
        }
        if fa == fb {
            self.same_family_default
        } else {
            self.cross_family_default
        }
    }
}

fn contains_token(haystack: &str, token: &str) -> bool {
    haystack
        .split(|c: char| !c.is_ascii_alphanumeric())
        .any(|part| part == token)
}

/// Normalize a model/lane identifier into its canonical model family for correlation lookup.
pub fn normalize_family(name: &str) -> String {
    let low = name.to_ascii_lowercase();
    if contains_token(&low, "formal")
        || contains_token(&low, "proof")
        || contains_token(&low, "rme")
    {
        "formal".to_string()
    } else if low.contains("gemini") || low.contains("vertex") || low.contains("neon") {
        "gemini".to_string()
    } else if low.contains("glm") || low.contains("zhipu") {
        "glm".to_string()
    } else if low.contains("deepseek") || contains_token(&low, "flash") {
        "deepseek".to_string()
    } else if low.contains("claude") || low.contains("opus") || low.contains("sonnet") {
        "claude".to_string()
    } else if low.contains("qwen") {
        "qwen".to_string()
    } else if low.contains("llama") || low.contains("ollama") {
        "ollama".to_string()
    } else {
        low
    }
}

/// Single observation from a detector lane on a candidate target.
#[derive(Debug, Clone)]
pub struct DetectorSignal {
    pub profile: DetectorProfile,
    /// `true` if the detector flagged a defect, `false` if clean.
    pub flagged: bool,
    /// Optional confidence multiplier in `(0.0, 1.0]` (default `1.0`).
    /// For LLM findings on a 1–10 scale, map `conf` smoothly without inverting the sign.
    pub strength: f64,
}

impl DetectorSignal {
    pub fn binary(profile: DetectorProfile, flagged: bool) -> Self {
        Self {
            profile,
            flagged,
            strength: 1.0,
        }
    }

    pub fn with_confidence(profile: DetectorProfile, flagged: bool, conf_1_to_10: u32) -> Self {
        let strength = if flagged {
            let c = conf_1_to_10.clamp(1, 10) as f64;
            // Smooth monotonic weight in [0.55, 1.0] so low-confidence claims carry less log-odds.
            0.50 + 0.05 * c
        } else {
            1.0
        };
        Self {
            profile,
            flagged,
            strength,
        }
    }
}

/// Formal verification status supplied by `crate::proof` for the target location.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FormalStatus {
    /// Deterministic pure-Rust RME / typestate violation proven (`0.00%` FP target).
    Proven,
    /// Deterministic negative-control guard proved the apparent local hazard is unreachable/safe.
    Discharged,
    /// Static prover could neither prove nor discharge (semantic/runtime boundary).
    Neutral,
}

impl FormalStatus {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Proven => "PROVEN",
            Self::Discharged => "DISCHARGED",
            Self::Neutral => "NEUTRAL",
        }
    }
}

/// EVOI routing verdict derived from posterior probability + Shannon epistemic entropy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvoiAction {
    /// High-certainty defect (`p >= confirm_threshold` or formal proof without discharge).
    AutoConfirm,
    /// High residual uncertainty (`H_2(p) >= entropy_threshold`) — allocate Stage 3/4 falsifier.
    EscalateFalsifier,
    /// High-certainty clean / discharged false positive (`p <= prune_threshold`).
    AutoPruneFp,
}

impl EvoiAction {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::AutoConfirm => "AUTO_CONFIRM",
            Self::EscalateFalsifier => "ESCALATE_FALSIFIER",
            Self::AutoPruneFp => "AUTO_PRUNE_FP",
        }
    }
}

/// Thresholds controlling the EVOI routing policy.
#[derive(Debug, Clone, Copy)]
pub struct EvoiPolicy {
    pub prior_bug_prob: f64,
    pub confirm_prob_threshold: f64,
    pub prune_prob_threshold: f64,
    pub escalate_entropy_threshold: f64,
}

impl Default for EvoiPolicy {
    fn default() -> Self {
        Self {
            prior_bug_prob: 0.25,
            confirm_prob_threshold: 0.85,
            prune_prob_threshold: 0.18,
            escalate_entropy_threshold: 0.35,
        }
    }
}

/// Full mathematical calibration output for one candidate finding or shard.
#[derive(Debug, Clone)]
pub struct CalibrationResult {
    pub prior_prob: f64,
    pub prior_log_odds: f64,
    pub posterior_log_odds: f64,
    pub posterior_prob: f64,
    /// Binary Shannon epistemic entropy `H_2(posterior_prob)` in `[0.0, 1.0]` bits.
    pub epistemic_entropy_bits: f64,
    /// Kish effective independent detector count `N_eff`.
    pub effective_detectors: f64,
    pub formal_status: FormalStatus,
    pub action: EvoiAction,
    pub per_lane_weights: Vec<(String, f64, f64)>,
}

/// Logit transform `ln(p / (1 - p))` safely clamped away from singularities and NaN.
pub fn logit(p: f64) -> f64 {
    let p = clamp_finite(p, 1e-9, 1.0 - 1e-9, 0.5);
    (p / (1.0 - p)).ln()
}

/// Inverse logit (logistic sigmoid) `1 / (1 + exp(-x))`, numerically stable for all finite `x`.
/// Maps `NaN` strictly to neutral `0.5` (symmetric with `logit(NaN) == 0.0`).
pub fn sigmoid(x: f64) -> f64 {
    if x.is_nan() {
        return 0.5;
    }
    if !x.is_finite() {
        return if x.is_sign_positive() { 1.0 } else { 0.0 };
    }
    if x >= 0.0 {
        1.0 / (1.0 + (-x).exp())
    } else {
        let e = x.exp();
        e / (1.0 + e)
    }
}

/// Binary Shannon entropy `H_2(p) = -p log2(p) - (1-p) log2(1-p)` in `[0.0, 1.0]` bits.
pub fn binary_shannon_entropy(p: f64) -> f64 {
    if !p.is_finite() || p <= 0.0 || p >= 1.0 {
        return 0.0;
    }
    -(p * p.log2() + (1.0 - p) * (1.0 - p).log2())
}

/// Compute order-invariant Kish-discounted correlated Bayesian posterior + EVOI action.
///
/// Properties guaranteed by construction:
/// 1. **Permutation invariance**: permuting `signals` produces the exact same `posterior_prob`
///    and `effective_detectors` (up to floating-point associativity `< 1e-12`).
/// 2. **Zero double-counting**: two identical-family detectors with `phi -> 1` approach `N_eff -> 1`.
/// 3. **Same-sign monotonicity floor**: adding a weaker correlated agreeing detector can never
///    dilute a stronger agreeing detector (`|sum w_i LLR_i| >= max |LLR_i|` per sign cluster).
/// 4. **Absorbing formal proof**: a 0%-FPR `FormalStatus::Proven` certificate cannot be outvoted
///    by correlated LLMs that missed the bug.
pub fn calibrate_posterior(
    signals: &[DetectorSignal],
    formal: FormalStatus,
    corr: &CorrelationMatrix,
    policy: EvoiPolicy,
) -> CalibrationResult {
    calibrate_with_confounder(signals, formal, corr, policy, false, None)
}

/// Confounder-aware Bayesian EVOI calibration incorporating AIS Alibi-D4 causal invariants:
/// - **Zero-Formal Comment Ceiling**: when `formal != Proven` and `comment_confounder` is true
///   (comments/docstrings intersect the target slice), pure-LLM consensus is capped strictly below
///   `confirm_prob_threshold`, forcing a 1-call comment-stripped Alibi-D4 check instead of
///   premature `AutoConfirm`.
/// - **Interventional Attenuation**: when `alibi_d4_stripped_flagged == Some(false)` (the verdict
///   flips to clean once comments are stripped), comment-polluted LLM consensus is dropped rather
///   than linearly outvoting the clean interventional check.
pub fn calibrate_with_confounder(
    signals: &[DetectorSignal],
    formal: FormalStatus,
    corr: &CorrelationMatrix,
    policy: EvoiPolicy,
    comment_confounder: bool,
    alibi_d4_stripped_flagged: Option<bool>,
) -> CalibrationResult {
    let prior_prob = clamp_finite(policy.prior_bug_prob, 0.01, 0.99, 0.25);
    // W3-S6: Sanitize all EVOI policy thresholds so NaN/Inf never silently bypasses
    // Alibi-D4 comment ceilings, FormalStatus::Discharged pruning, or entropy escalation.
    let confirm_threshold = clamp_finite(policy.confirm_prob_threshold, 0.01, 0.999, 0.85);
    let prune_threshold = clamp_finite(policy.prune_prob_threshold, 0.001, 0.99, 0.15);
    let escalate_entropy_threshold =
        clamp_finite(policy.escalate_entropy_threshold, 0.0, 1.0, 0.50);
    let prior_log_odds = logit(prior_prob);

    // Interventional Alibi-D4 Attenuation: if stripping comments flips verdict to clean
    // and there is no formal proof, drop comment-polluted LLMs cleanly.
    if formal != FormalStatus::Proven && alibi_d4_stripped_flagged == Some(false) {
        let stripped_llr = DetectorProfile::new("alibi-d4-stripped", "alibi", 0.92, 0.05, true)
            .log_likelihood_ratio(false);
        let post_lo = prior_log_odds + stripped_llr;
        let post_p = sigmoid(post_lo);
        return CalibrationResult {
            prior_prob,
            prior_log_odds,
            posterior_log_odds: post_lo,
            posterior_prob: post_p,
            epistemic_entropy_bits: binary_shannon_entropy(post_p),
            effective_detectors: 1.0,
            formal_status: formal,
            action: EvoiAction::AutoPruneFp,
            per_lane_weights: vec![("alibi-d4-stripped".into(), 1.0, stripped_llr)],
        };
    }

    let mut all_signals: Vec<DetectorSignal> = signals.to_vec();

    // Inject orthogonal formal-prover oracle signal (phi = 0.0 against all LLMs).
    match formal {
        FormalStatus::Proven => {
            all_signals.push(DetectorSignal::binary(
                DetectorProfile::new("formal-prover", "formal", 0.995, 0.002, true),
                true,
            ));
        }
        FormalStatus::Discharged => {
            all_signals.push(DetectorSignal::binary(
                DetectorProfile::new("formal-discharge", "formal", 0.97, 0.03, true),
                false,
            ));
        }
        FormalStatus::Neutral => {}
    }

    if alibi_d4_stripped_flagged == Some(true) {
        all_signals.push(DetectorSignal::binary(
            DetectorProfile::new("alibi-d4-stripped", "alibi", 0.92, 0.05, true),
            true,
        ));
    }

    // Separate Kish weighting over active (non-abstaining) LLM lanes with same-sign cluster floor,
    // plus unattenuated formal/interventional oracles (`phi = 0.0`).
    let mut llm_pos_sum = 0.0_f64;
    let mut llm_pos_max = 0.0_f64;
    let mut llm_neg_sum = 0.0_f64;
    let mut llm_neg_min = 0.0_f64;
    let mut formal_sum = 0.0_f64;
    let mut effective_detectors = 0.0_f64;
    let mut per_lane_weights = Vec::with_capacity(all_signals.len());

    for (i, sig_i) in all_signals.iter().enumerate() {
        let raw_llr = sig_i.profile.log_likelihood_ratio(sig_i.flagged)
            * clamp_finite(sig_i.strength, 0.1, 1.0, 1.0);
        if raw_llr.abs() < 1e-12 {
            // Abstention exclusion: abstaining lanes neither contribute nor dilute active peers.
            continue;
        }
        let mut phi_sum = 0.0_f64;
        for (j, sig_j) in all_signals.iter().enumerate() {
            if i == j {
                continue;
            }
            let llr_j = sig_j.profile.log_likelihood_ratio(sig_j.flagged);
            if llr_j.abs() < 1e-12 {
                continue;
            }
            let phi = corr.phi(&sig_i.profile, &sig_j.profile);
            if phi > 0.0 {
                phi_sum += phi;
            }
        }
        let weight = 1.0 / (1.0 + phi_sum);
        let weighted_llr = weight * raw_llr;
        effective_detectors += weight;
        per_lane_weights.push((sig_i.profile.id.clone(), weight, weighted_llr));

        if sig_i.profile.is_formal_oracle {
            formal_sum += weighted_llr;
        } else if weighted_llr > 0.0 {
            llm_pos_sum += weighted_llr;
            llm_pos_max = llm_pos_max.max(raw_llr);
        } else {
            llm_neg_sum += weighted_llr;
            llm_neg_min = llm_neg_min.min(raw_llr);
        }
    }

    // Enforce same-sign cluster monotonicity floor: adding a weaker correlated agreeing lane
    // can never shrink the cluster below its strongest agreeing member.
    let pos_contrib = if llm_pos_max > 0.0 {
        llm_pos_sum.max(llm_pos_max)
    } else {
        0.0
    };
    let neg_contrib = if llm_neg_min < 0.0 {
        llm_neg_sum.min(llm_neg_min)
    } else {
        0.0
    };

    let mut posterior_log_odds = prior_log_odds + formal_sum + pos_contrib + neg_contrib;

    // Absorbing Formal Proof Override: a 0%-FPR formal RME/typestate proof cannot be outvoted
    // by correlated LLMs that missed the bug.
    if formal == FormalStatus::Proven {
        posterior_log_odds = posterior_log_odds.max(logit(0.99));
    }

    let mut posterior_prob = sigmoid(posterior_log_odds);

    // Zero-Formal Comment Ceiling (Alibi-D4 causal guard):
    // When no formal proof exists and comments intersect the slice, cap pure-LLM consensus
    // below `confirm_prob_threshold` until comment-stripped Alibi-D4 verifies it.
    let comment_capped = formal != FormalStatus::Proven
        && comment_confounder
        && alibi_d4_stripped_flagged.is_none()
        && posterior_prob >= confirm_threshold;
    if comment_capped {
        let ceiling = clamp_finite(confirm_threshold - 0.06, 0.51, 0.84, 0.79);
        posterior_prob = posterior_prob.min(ceiling);
        posterior_log_odds = logit(posterior_prob);
    }

    let epistemic_entropy_bits = binary_shannon_entropy(posterior_prob);

    let action = if formal == FormalStatus::Proven {
        EvoiAction::AutoConfirm
    } else if comment_capped {
        EvoiAction::EscalateFalsifier
    } else if formal == FormalStatus::Discharged && posterior_prob < confirm_threshold {
        EvoiAction::AutoPruneFp
    } else if posterior_prob >= confirm_threshold {
        EvoiAction::AutoConfirm
    } else if posterior_prob <= prune_threshold {
        EvoiAction::AutoPruneFp
    } else if epistemic_entropy_bits >= escalate_entropy_threshold {
        EvoiAction::EscalateFalsifier
    } else if posterior_prob >= 0.50 {
        EvoiAction::AutoConfirm
    } else {
        EvoiAction::AutoPruneFp
    };

    CalibrationResult {
        prior_prob,
        prior_log_odds,
        posterior_log_odds,
        posterior_prob,
        epistemic_entropy_bits,
        effective_detectors,
        formal_status: formal,
        action,
        per_lane_weights,
    }
}

/// Default calibrated detector profile inferred from a model/file label.
pub fn default_profile_for_label(label: &str) -> DetectorProfile {
    let fam = normalize_family(label);
    match fam.as_str() {
        "formal" => DetectorProfile::new(label, "formal", 0.72, 0.005, true),
        "glm" => DetectorProfile::new(label, "glm", 0.917, 0.083, false),
        "deepseek" => DetectorProfile::new(label, "deepseek", 0.833, 0.083, false),
        "gemini" => DetectorProfile::new(label, "gemini", 0.917, 0.250, false),
        "claude" => DetectorProfile::new(label, "claude", 0.930, 0.060, false),
        _ => DetectorProfile::new(label, &fam, 0.820, 0.150, false),
    }
}

/// Serialize a `CalibrationResult` to compact deterministic JSON.
pub fn calibration_to_json(res: &CalibrationResult) -> String {
    let lanes: Vec<String> = res
        .per_lane_weights
        .iter()
        .map(|(id, w, wllr)| {
            format!(
                "{{\"lane\":{},\"kish_weight\":{:.4},\"weighted_llr\":{:.4}}}",
                json::escape_str(id),
                w,
                wllr
            )
        })
        .collect();
    format!(
        "{{\"prior_prob\":{:.4},\"posterior_prob\":{:.4},\"posterior_log_odds\":{:.4},\"epistemic_entropy_bits\":{:.4},\"effective_detectors\":{:.4},\"formal_status\":{},\"evoi_action\":{},\"lanes\":[{}]}}",
        res.prior_prob,
        res.posterior_prob,
        res.posterior_log_odds,
        res.epistemic_entropy_bits,
        res.effective_detectors,
        json::escape_str(res.formal_status.as_str()),
        json::escape_str(res.action.as_str()),
        lanes.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binary_entropy_boundaries_and_peak() {
        assert_eq!(binary_shannon_entropy(0.0), 0.0);
        assert_eq!(binary_shannon_entropy(1.0), 0.0);
        assert!((binary_shannon_entropy(0.5) - 1.0).abs() < 1e-12);
        assert!(binary_shannon_entropy(0.25) > 0.80 && binary_shannon_entropy(0.25) < 0.82);
    }

    #[test]
    fn calibration_is_permutation_invariant_across_model_orders() {
        let corr = CorrelationMatrix::empirical_default();
        let policy = EvoiPolicy::default();
        let s_glm = DetectorSignal::with_confidence(default_profile_for_label("glm-5.4"), true, 9);
        let s_ds = DetectorSignal::with_confidence(default_profile_for_label("deepseek"), true, 8);
        let s_gem =
            DetectorSignal::with_confidence(default_profile_for_label("vertex-gemini"), false, 10);

        let r1 = calibrate_posterior(
            &[s_glm.clone(), s_ds.clone(), s_gem.clone()],
            FormalStatus::Neutral,
            &corr,
            policy,
        );
        let r2 = calibrate_posterior(&[s_gem, s_glm, s_ds], FormalStatus::Neutral, &corr, policy);
        assert!((r1.posterior_prob - r2.posterior_prob).abs() < 1e-12);
        assert!((r1.effective_detectors - r2.effective_detectors).abs() < 1e-12);
        assert_eq!(r1.action, r2.action);
    }

    #[test]
    fn correlated_pair_is_discounted_compared_to_independent_pair() {
        let corr = CorrelationMatrix::empirical_default();
        let policy = EvoiPolicy::default();

        // GLM + DeepSeek (phi = 0.798)
        let corr_res = calibrate_posterior(
            &[
                DetectorSignal::binary(default_profile_for_label("glm-5.4"), true),
                DetectorSignal::binary(default_profile_for_label("deepseek"), true),
            ],
            FormalStatus::Neutral,
            &corr,
            policy,
        );

        // DeepSeek + Gemini (phi = 0.427, more orthogonal) -> higher N_eff!
        let ortho_res = calibrate_posterior(
            &[
                DetectorSignal::binary(default_profile_for_label("deepseek"), true),
                DetectorSignal::binary(default_profile_for_label("vertex-gemini"), true),
            ],
            FormalStatus::Neutral,
            &corr,
            policy,
        );

        assert!(
            ortho_res.effective_detectors > corr_res.effective_detectors,
            "orthogonal pair N_eff ({}) must exceed highly correlated pair ({})",
            ortho_res.effective_detectors,
            corr_res.effective_detectors
        );
        assert!(corr_res.effective_detectors < 1.2);
    }

    #[test]
    fn formal_proof_and_formal_discharge_steer_evoi_cleanly() {
        let corr = CorrelationMatrix::empirical_default();
        let policy = EvoiPolicy::default();

        // Single missed LLM + deterministic formal proof -> AutoConfirm
        let proven = calibrate_posterior(
            &[DetectorSignal::binary(
                default_profile_for_label("deepseek"),
                false,
            )],
            FormalStatus::Proven,
            &corr,
            policy,
        );
        assert_eq!(proven.action, EvoiAction::AutoConfirm);
        assert!(proven.posterior_prob > 0.75);

        // Single noisy LLM FP + deterministic mathematical discharge -> AutoPruneFp
        let discharged = calibrate_posterior(
            &[DetectorSignal::binary(
                default_profile_for_label("vertex-gemini"),
                true,
            )],
            FormalStatus::Discharged,
            &corr,
            policy,
        );
        assert_eq!(discharged.action, EvoiAction::AutoPruneFp);

        // Disagreement with neutral formal status -> high entropy -> EscalateFalsifier
        let uncertain = calibrate_posterior(
            &[
                DetectorSignal::binary(default_profile_for_label("glm-5.4"), true),
                DetectorSignal::binary(default_profile_for_label("deepseek"), false),
                DetectorSignal::binary(default_profile_for_label("vertex-gemini"), false),
            ],
            FormalStatus::Neutral,
            &corr,
            policy,
        );
        assert_eq!(uncertain.action, EvoiAction::EscalateFalsifier);
        assert!(uncertain.epistemic_entropy_bits >= policy.escalate_entropy_threshold);
    }

    #[test]
    fn nan_inputs_never_poison_posterior_or_profiles() {
        let prof = DetectorProfile::new("bad", "custom", f64::NAN, f64::INFINITY, false);
        assert!(prof.tpr.is_finite() && prof.fpr.is_finite());
        assert!(logit(f64::NAN).is_finite());
        let mut corr = CorrelationMatrix::empirical_default();
        corr.set("a", "b", f64::NAN);
        let res = calibrate_posterior(
            &[DetectorSignal {
                profile: prof,
                flagged: true,
                strength: f64::NAN,
            }],
            FormalStatus::Neutral,
            &corr,
            EvoiPolicy {
                prior_bug_prob: f64::NAN,
                ..EvoiPolicy::default()
            },
        );
        assert!(res.posterior_prob.is_finite());
        assert!(res.epistemic_entropy_bits.is_finite());
    }

    #[test]
    fn ais_audit_invariants_cluster_floor_absorbing_proof_and_alibi_d4_attenuation() {
        let corr = CorrelationMatrix::empirical_default();
        let policy = EvoiPolicy::default();

        // 1. Same-sign monotonicity floor: adding a weaker correlated agreeing lane never weakens total LLR.
        let strong = DetectorProfile::new("strong", "glm", 0.96, 0.01, false);
        let weak = DetectorProfile::new("weak", "deepseek", 0.65, 0.40, false);
        let solo = calibrate_posterior(
            &[DetectorSignal::binary(strong.clone(), true)],
            FormalStatus::Neutral,
            &corr,
            policy,
        );
        let pair = calibrate_posterior(
            &[
                DetectorSignal::binary(strong, true),
                DetectorSignal::binary(weak, true),
            ],
            FormalStatus::Neutral,
            &corr,
            policy,
        );
        assert!(
            pair.posterior_log_odds >= solo.posterior_log_odds - 1e-12,
            "adding weaker agreeing peer must not shrink LLR ({} < {})",
            pair.posterior_log_odds,
            solo.posterior_log_odds
        );

        // 2. Absorbing formal proof: 3 LLMs all missing a proven bug cannot outvote FormalStatus::Proven.
        let proven_override = calibrate_posterior(
            &[
                DetectorSignal::binary(default_profile_for_label("glm-5.4"), false),
                DetectorSignal::binary(default_profile_for_label("deepseek"), false),
                DetectorSignal::binary(default_profile_for_label("vertex-gemini"), false),
            ],
            FormalStatus::Proven,
            &corr,
            policy,
        );
        assert_eq!(proven_override.action, EvoiAction::AutoConfirm);
        assert!(proven_override.posterior_prob >= 0.98);

        // 3. Zero-Formal Comment Ceiling + Interventional Alibi-D4 Attenuation:
        // Unanimous LLM FP driven by a stale comment must escalate instead of AutoConfirm,
        // and once stripped Alibi-D4 flips to clean, must immediately AutoPruneFp.
        let unanimous_comment = calibrate_with_confounder(
            &[
                DetectorSignal::binary(default_profile_for_label("glm-5.4"), true),
                DetectorSignal::binary(default_profile_for_label("deepseek"), true),
                DetectorSignal::binary(default_profile_for_label("vertex-gemini"), true),
            ],
            FormalStatus::Neutral,
            &corr,
            policy,
            true,
            None,
        );
        assert_eq!(unanimous_comment.action, EvoiAction::EscalateFalsifier);
        assert!(unanimous_comment.posterior_prob < policy.confirm_prob_threshold);

        let after_d4_clean = calibrate_with_confounder(
            &[
                DetectorSignal::binary(default_profile_for_label("glm-5.4"), true),
                DetectorSignal::binary(default_profile_for_label("deepseek"), true),
                DetectorSignal::binary(default_profile_for_label("vertex-gemini"), true),
            ],
            FormalStatus::Neutral,
            &corr,
            policy,
            true,
            Some(false),
        );
        assert_eq!(after_d4_clean.action, EvoiAction::AutoPruneFp);
        assert!(after_d4_clean.posterior_prob < 0.20);
    }

    #[test]
    fn neon_review_regressions_prune_threshold_same_family_phi_and_family_tokens() {
        let mut corr = CorrelationMatrix::empirical_default();
        // 1. P1: prune_prob_threshold must take effect directly (symmetric with confirm_prob_threshold)
        let qwen_clean = calibrate_posterior(
            &[DetectorSignal::binary(
                default_profile_for_label("qwen"),
                false,
            )],
            FormalStatus::Neutral,
            &corr,
            EvoiPolicy::default(),
        );
        assert!(qwen_clean.posterior_prob <= EvoiPolicy::default().prune_prob_threshold);
        assert_eq!(qwen_clean.action, EvoiAction::AutoPruneFp);

        // 2. P2: explicit same-family corr.set("glm", "glm", 0.95) must override same_family_default
        corr.set("glm", "glm", 0.95);
        let g1 = default_profile_for_label("glm-5.4");
        let g2 = default_profile_for_label("zhipu-glm");
        assert!((corr.phi(&g1, &g2) - 0.95).abs() < 1e-12);

        // 3. P2: "hermes-3-llama" must NOT match "rme" as formal oracle; "vertex-flash" -> "gemini"
        let hermes = default_profile_for_label("hermes-3-llama");
        assert!(!hermes.is_formal_oracle);
        assert_eq!(hermes.family, "ollama");
        assert_eq!(normalize_family("vertex-flash"), "gemini");
        assert_eq!(normalize_family("neon-flash"), "gemini");
        assert_eq!(normalize_family("formal-rme"), "formal");

        // 4. Neon Pass-2 P2: sigmoid(±NaN) must return neutral 0.5, never 1.0 or 0.0
        assert!((sigmoid(f64::NAN) - 0.5).abs() < 1e-12);
        assert!((sigmoid(-f64::NAN) - 0.5).abs() < 1e-12);
        assert_eq!(sigmoid(f64::INFINITY), 1.0);
        assert_eq!(sigmoid(f64::NEG_INFINITY), 0.0);
    }
}
