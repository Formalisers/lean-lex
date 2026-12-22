import Lake
open Lake DSL

-- LeanLex: a dictionary whose definitions compile. Self-contained, stdlib-only,
-- Mathlib-free; builds standalone with `lake build` (~1s). Lean v4.36.0.
-- Modules live under the root `FormalisersLeanLex`, declarations in the namespace
-- `Formalisers.LeanLex`, and the package is `formalisers-lean-lex`, so a project can
-- require this library next to another Lean package called `lean-lex` or with a root
-- module `LeanLex` without a clash. The module root is one component on purpose: Lean
-- resolves a module by the first search-path entry holding a directory named after its
-- root, so two packages must never share a root directory such as `Formalisers/`.
package «formalisers-lean-lex» where

@[default_target]
lean_lib «FormalisersLeanLex» where
  roots := #[`FormalisersLeanLex, `FormalisersLeanLex.Pilot, `FormalisersLeanLex.BlogTerms,
    `FormalisersLeanLex.LegalTerms]
