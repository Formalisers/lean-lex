import Lake
open Lake DSL

-- LeanLex: a dictionary whose definitions compile. Self-contained, stdlib-only,
-- Mathlib-free; builds standalone with `lake build` (~1s). Lean v4.36.0.
-- Modules live under `Formalisers.LeanLex` and the package is `formalisers-lean-lex`,
-- so a project can require this library next to another Lean package called
-- `lean-lex` or with a root module `LeanLex` without a clash.
package «formalisers-lean-lex» where

@[default_target]
lean_lib «FormalisersLeanLex» where
  roots := #[`Formalisers.LeanLex, `Formalisers.LeanLex.Pilot, `Formalisers.LeanLex.BlogTerms,
    `Formalisers.LeanLex.LegalTerms]
