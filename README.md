# LeanLex

**A dictionary whose definitions compile.**

LeanLex is a small Lean 4 library in which dictionary entries carry a graded
definition (full `iff`, necessary, sufficient, prototype or declared primitive)
and, where a definition is claimed, a Lean anchor that *is* the definition.
Well-formedness of a dictionary is decidable and checked by the kernel, so a
circular or over-claimed definition fails the build.

## Contents

| File | Contents |
|------|----------|
| `FormalisersLeanLex.lean` | The engine: definition grades, signifiers, entries, decidable well-formedness, grounding traces, polysemy detection, typed relational edges, analogy conjectures and their verifier. |
| `FormalisersLeanLex/Pilot.lean` | A pilot dictionary over a kinship object language: entries across all definition grades and several language tags, relational facts, a distributional "shadow", and the no-contamination theorem (distributional facts never leak into derived conclusions). |
| `FormalisersLeanLex/BlogTerms.lean` | Ten further entries for terms from essays on formal verification and AI agents. |
| `FormalisersLeanLex/LegalTerms.lean` | Legal entries (UK, EU, Australia, US, California), each with a source, anchored on LawLib declarations. |

Stdlib only, no Mathlib. All proofs are kernel-checked; no `sorry`, no `native_decide`.

## Use

```lean
-- lakefile.lean
require «formalisers-lean-lex» from git "https://github.com/Formalisers/lean-lex.git" @ "<commit>"

-- a Lean file
import FormalisersLeanLex
import FormalisersLeanLex.Pilot
open Formalisers.LeanLex
```

## Module names

Modules live under the root `FormalisersLeanLex`, declarations in the namespace `Formalisers.LeanLex`, and the Lake package is `formalisers-lean-lex`. Other public Lean projects already use the package name `lean-lex` and the root module `LeanLex`; the new names let a project depend on both without a duplicate module or package. The module root is a single component because Lean finds a module through the first search-path entry that holds a directory named after its root, so two packages sharing a root directory (such as `Formalisers/`) would shadow each other. The repository and the name LeanLex are unchanged.

| Old | New |
|-----|-----|
| `require «lean-lex» from git ...` | `require «formalisers-lean-lex» from git ...` |
| `import LeanLex` | `import FormalisersLeanLex` |
| `import Pilot` | `import FormalisersLeanLex.Pilot` |
| `import BlogTerms` | `import FormalisersLeanLex.BlogTerms` |
| `import LegalTerms` | `import FormalisersLeanLex.LegalTerms` |
| `open LeanLex`, `LeanLex.Entry`, `LeanLex.Pilot.dict` | `open Formalisers.LeanLex`, `Formalisers.LeanLex.Entry`, `Formalisers.LeanLex.Pilot.dict` |

## Build

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0`).

```sh
lake build
```

## Licence

Apache License 2.0: see `LICENSE` and `NOTICE`.

