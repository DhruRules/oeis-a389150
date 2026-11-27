# The eleven terms of OEIS A389150

**Dhruvik Patel, with OpenAI Codex** · November 27, 2026

Juri-Stepan Gerasimov asked whether finitely many positive nonprimes
`n` satisfy `gcd(d² − 1, n) > 1` for every proper positive divisor `d`.
There are exactly eleven. In increasing order they are

```text
1, 6, 30, 42, 870, 930, 1722, 1806, 863970, 2963562, 2967006.
```

Exactly four are midpoints of twin primes, namely **6, 30, 42, and 1722**.
Gerasimov had already listed all eleven and identified these four in 2025.
Robert Israel established squarefreeness and divisibility by six for the
composite terms and gave a lower bound for a possible twelfth term. This
paper proves both lists are exhaustive. [OEIS A389150](https://oeis.org/A389150)
and [its revision history](https://oeis.org/history?seq=A389150).

## Proof

Let `n > 6` be a composite solution and `q` its largest prime factor. Removing
`q` gives a smaller solution `m = n/q`. The proof shows that `m` divides
`q² − 1` and `q` divides `m² − 1`. Squarefreeness forces `q = m − 1` or
`q = m + 1`. Conversely, each prime neighbor of a composite solution gives
another solution by multiplication. Starting at six gives a finite tree.
The manuscript contains the descent proof and all neighbor factorizations.
[Read the two-page manuscript](output/pdf/A389150-Patel.pdf).

## Verification

The statements of record are `A389150.classification` and
`A389150.twin_prime_intersection`. The first release was checked with
Lean 4.33.1. The Palomar project targets Lean 4.35.0-rc2. The proofs use
`propext`, `Classical.choice`, and `Quot.sound`.
[Read the Lean proofs](A389150.lean).

With Lean installed through elan, run the following commands at the repository root.

```sh
lake exe cache get
lake build
python verify_tree.py
```

`lean-toolchain` and `lake-manifest.json` pin the environment. The independent
Python verifier tests every proper divisor of each listed composite and
reconstructs the possible extensions using modular square roots and a prime
sieve. [Arithmetic verifier](verify_tree.py).

[Challenge.lean](Challenge.lean) gives Palomar's statement-only copy. Its
two placeholders are expected. [comparator.json](comparator.json) points
to the complete proofs in [A389150.lean](A389150.lean).

## Contributions and licenses

Dhruvik Patel selected the problem, directed the investigation, reviewed and
checked most proof steps, and is sharing the derivation, written proof, and
Lean formalization. OpenAI Codex developed the argument, drafted the
manuscript and Lean proofs, and implemented the independent arithmetic checks.

The code and repository materials are licensed under Apache-2.0. The manuscript
text and table, including their PDF rendering, are licensed under CC BY 4.0.
[Repository license](LICENSE) · [Manuscript license](LICENSE-manuscript.txt).
