#![forbid(unsafe_code)]
//! `deepbug` v5.0 — Zero-unsafe, zero-dependency neuro-symbolic formal-proof & dual-entropy OSS bug hunter.

pub mod autopilot;
pub mod bayesian;
pub mod bench;
pub mod entropy;
mod execution;
pub mod falsify;
pub mod hunt;
pub mod json;
pub mod lean_bridge;
pub mod pipeline;
pub mod policy;
pub mod proof;
pub mod provider;
pub mod report;
pub mod slicer;
pub mod solve;
mod spec;
pub mod symbolic;
pub mod variant;
