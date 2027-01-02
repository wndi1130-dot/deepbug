-- Selected templates from the supplied DeepBugLaws.lean, Lean 4.35 Init only.
-- @collision
theorem delimiter_concat_non_injective {α : Type} (d : List α) (hd : d ≠ []) :
    ∃ a₁ b₁ a₂ b₂ : List α, (a₁, b₁) ≠ (a₂, b₂) ∧ a₁ ++ d ++ b₁ = a₂ ++ d ++ b₂ := by
  refine ⟨[], d, d, [], ?_, ?_⟩
  · intro h
    have h1 : ([] : List α) = d := congrArg Prod.fst h
    exact hd h1.symm
  · simp

-- @length-prefix
theorem length_prefix_encoding_injective {α : Type} :
    ∀ a₁ b₁ a₂ b₂ : List α,
      a₁.length = a₂.length → a₁ ++ b₁ = a₂ ++ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  intro a₁ b₁ a₂ b₂ hlen happ
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil =>
      simp at happ
      exact ⟨rfl, happ⟩
    | cons x xs =>
      simp at hlen
  | cons y ys ih =>
    cases a₂ with
    | nil =>
      simp at hlen
    | cons x xs =>
      simp at hlen happ
      rcases happ with ⟨hyx, hrest⟩
      rcases ih xs hlen hrest with ⟨hys, hbs⟩
      exact ⟨by rw [hyx, hys], hbs⟩

-- @path-prefix
theorem path_prefix_not_segment_contained :
    let baseChars := "/srv/app".toList
    let escapeChars := "/srv/app-secret".toList
    let baseSegs := ["srv", "app"]
    let escapeSegs := ["srv", "app-secret"]
    List.isPrefixOf baseChars escapeChars = true ∧
    List.isPrefixOf baseSegs escapeSegs = false := by
  decide +kernel

-- @bounds
theorem constructor_lower_bound_no_underflow (w k c : Nat) (hck : c ≤ k) :
    (max w k - c) + c = max w k := by
  have hle : c ≤ max w k := Nat.le_trans hck (Nat.le_max_right w k)
  exact Nat.sub_add_cancel hle

-- @domain-emptiness
theorem domain_emptiness_witness : ∃ x c : Nat, x < c :=
  ⟨0, 1, by decide +kernel⟩

-- @nan-order
inductive FloatExt where
  | num (n : Nat)
  | nan
  deriving DecidableEq

def buggyNanCmp : FloatExt → FloatExt → Ordering
  | .num a, .num b => compare a b
  | _, _ => .eq

theorem nan_unwrap_or_eq_breaks_transitivity :
    buggyNanCmp (.num 1) .nan = .eq ∧
    buggyNanCmp .nan (.num 0) = .eq ∧
    buggyNanCmp (.num 1) (.num 0) ≠ .eq := by
  decide +kernel

-- @state
structure PatchState (T : Type) where
  target : T
  backup : Option T
  deriving DecidableEq

-- @overwrite
def unguardedInstall {T : Type} (patched : T) (s : PatchState T) : PatchState T :=
  { target := patched, backup := some s.target }

theorem unguarded_install_corrupts_backup {T : Type} (orig patched : T) (hne : patched ≠ orig) :
    (unguardedInstall patched (unguardedInstall patched { target := orig, backup := none })).backup
      ≠ some orig := by
  simp [unguardedInstall, hne]

-- @idempotence
def guardedInstall {T : Type} (patched : T) (s : PatchState T) : PatchState T :=
  { target := patched
    backup := match s.backup with
      | none => some s.target
      | some b => some b }

theorem guarded_install_is_idempotent {T : Type} (patched : T) (s : PatchState T) :
    guardedInstall patched (guardedInstall patched s) = guardedInstall patched s := by
  cases hb : s.backup <;> simp [guardedInstall, hb]

-- @lift
theorem scale_invariant_oracle_strict_lift (e r : Nat) (hr : 0 < r) (hle : r ≤ e) :
    e - r < e := by
  omega

-- @pass-at-two
theorem verifier_guided_pass_at_2_strictly_better (f d : Nat) (hf : 0 < f) (hfd : f < d) :
    f * f < f * d := by
  exact Nat.mul_lt_mul_of_pos_left hfd hf
