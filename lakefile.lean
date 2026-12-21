import Lake
open Lake DSL

-- LeanLex: a dictionary whose definitions compile. Self-contained, stdlib-only,
-- Mathlib-free; builds standalone with `lake build` (~1s). Lean v4.36.0.
package «lean-lex» where

@[default_target]
lean_lib «LeanLex» where
  roots := #[`LeanLex, `Pilot, `BlogTerms, `LegalTerms]
