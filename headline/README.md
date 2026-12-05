# Fixed-table identification of a hidden cycle affinity

This Lean formalization proves Theorem 1 of Mark Gladden's manuscript
*Hidden cycle affinities from one stationary sensor: finite interventions,
realizability, and kinetic limits*, edition C109 v0.4.

For every cycle length and each fixed admissible finite graph and positive
readout-weight vector, a nonzero polynomial in the original rates defines a
nonempty, open, dense subset of the positive rate space. The baseline and the
two prescribed readings for each singleton and unordered pair identify the
entire positive intervention response and the oriented affinity. Compatible
finite models may have independent exteriors, weights and gains.

The exact manuscript is [included here](paper/c109_manuscript_v0_4_finaldraft.pdf).
The Comparator target is `C109Palomar.generic_fixed_table_identification`.
The proof uses Lean 4.36.0 and the pinned Mathlib dependency.

Mark Gladden designed and directed the research through EQP AI and is the
responsible maintainer (GitHub `VanGogh7777`). AI systems contributed to the
manuscript and wrote the Lean proofs. The included AbPh Lean sources and
manuscript are licensed under [Apache-2.0](LICENSE).
