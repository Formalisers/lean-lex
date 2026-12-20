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
| `LeanLex.lean` | The engine: definition grades, signifiers, entries, decidable well-formedness, grounding traces, polysemy detection, typed relational edges, analogy conjectures and their verifier. |
| `Pilot.lean` | A pilot dictionary over a kinship object language: entries across all definition grades and several language tags, relational facts, a distributional "shadow", and the no-contamination theorem (distributional facts never leak into derived conclusions). |
| `BlogTerms.lean` | Ten further entries for terms from essays on formal verification and AI agents. |

Stdlib only, no Mathlib. All proofs are kernel-checked; no `sorry`, no `native_decide`.

## Build

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0`).

```sh
lake build
```

## Licence

Apache License 2.0: see `LICENSE` and `NOTICE`.

