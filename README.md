# Intval2Lean

Intval2Lean is a Julia library that formalizes mathematical claims obtained from verified numerical computations and proves them again in Lean 4. It takes the inputs and result of a numerical operation and writes a `.lean` file containing the corresponding theorem and its proof.

## How it works

<a id="benefits"></a>

**The checked theorem can be reused as a lemma in other Lean proofs.** Its validity is **independent of the numerical library’s correctness**. Here is the complete workflow for an interval matrix sum.

### 1. Compute a candidate in INTLAB

In MATLAB with INTLAB initialized, `infsup(L,U)` builds an interval matrix whose $(i,j)$ entry is $[L_{ij},U_{ij}]$. Every entry of both matrices below has positive width. [INTLAB interval arithmetic](https://www.tuhh.de/ti3/rump/intlab/demos/html/dintval.html)

```matlab
A = infsup([1 2; 3 4], [2 3; 4 5]);
B = infsup([-1 0; 1 2], [1 1; 2 4]);
C = A + B;
```

The candidate output is

```math
C=\begin{pmatrix}
{[0,3]} & {[2,4]} \\
{[4,6]} & {[6,9]}
\end{pmatrix}.
```

To export these three matrices, run `addpath('interop/intlab', 'examples'); intlab_sum('square-sum.toml');` from the repository root in MATLAB. [Runnable INTLAB example](examples/intlab_sum.m)

### 2. Translate the result into a Lean proposition

The generated file records the three interval matrices as pairs of exact rational endpoints. The proposition in the `#check` line is the **type of the generated theorem**.

```lean
def inputA : Boxes 2 2 :=
  ![![⟨1, 2⟩, ⟨2, 3⟩], ![⟨3, 4⟩, ⟨4, 5⟩]]
def inputB : Boxes 2 2 :=
  ![![⟨(-1), 1⟩, ⟨0, 1⟩], ![⟨1, 2⟩, ⟨2, 4⟩]]
def output : Boxes 2 2 :=
  ![![⟨0, 3⟩, ⟨2, 4⟩], ![⟨4, 6⟩, ⟨6, 9⟩]]

#check ∀ (A : Family inputA) (B : Family inputB),
  Encloses output (A.val + B.val)
```

`Family inputA` consists of all real matrices whose entries lie in the intervals of `inputA`. The proposition says that for **every** such $A$ and $B$, each entry of their sum belongs to the corresponding interval of $C$. [Exact input and output definitions](examples/SquareSum.lean)

### 3. Generate and check the proof

Intval2Lean emits this declaration. The last line is the proof term for the matrices `A` and `B`.

```lean
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val + B.val) :=
  enclosed_add (by decide +kernel) A B
```

The lemma `enclosed_add` reduces the claim to two rational inequalities per entry. For the top-left entry, $[1,2]+[-1,1]\subseteq[0,3]$ requires $0\le 1+(-1)$ and $2+1\le 3$. The term produced by `by decide +kernel` proves all eight inequalities. **The Lean kernel checks the complete proof term** against the proposition in step 2. [Addition lemma](Intval2Lean/Matrix.lean)

<details>
<summary>The proof term printed by Lean</summary>

With `set_option pp.proofs true`, Lean prints the body of `result` as

```lean
fun A B => enclosed_add result._proof_1_1 A B
```

The generated helper `result._proof_1_1` proves the endpoint conditions for every pair of indices. Its printed body is `of_decide_eq_true (id (Eq.refl true))` because the decision procedure for these bounds reduces to `true`.

</details>

After [installation](#getting-started), run the following command to check the claim exported in step 1 and write the proof file.

```sh
julia --project=. bin/intval2lean.jl check square-sum.toml SquareSum.lean
```

## Getting started

Install Julia 1.10 or later in the 1.x series and [Elan](https://github.com/leanprover/elan). The repository pins Lean, Mathlib and LeanCert.

```sh
gh repo clone ryendo/Intval2Lean
cd Intval2Lean
julia --project=. -e 'using Pkg; Pkg.instantiate()'
lake exe cache get
lake build
```

From the repository root, verify the [square matrix product](examples/square-product.toml) and save its Lean proof.

```console
$ julia --project=. bin/intval2lean.jl check examples/square-product.toml SquareProduct.lean
'Intval2Lean.Generated.Case_SquareProduct.result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The output lists the theorem’s axiom dependencies. The audit permits only the three shown above. [Axiom audit](Intval2Lean/Audit.lean)

<details>
<summary>Migrating from Int2Lean</summary>

Update Julia and Lean imports to `Intval2Lean` and regenerate certificates, or replay archived files at [the pre-rename revision](https://github.com/ryendo/Intval2Lean/tree/1f7a40e0eef857284e4cebcb52479abe51d4e187).

</details>

## Verify an interval matrix product

Let $x\in[1,2]$ and $y\in[3,4]$. Multiplying the two matrices gives

```math
A=\begin{pmatrix}x&1\\2&y\end{pmatrix},\qquad
B=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
AB=\begin{pmatrix}x+1&x+2\\2+y&2+2y\end{pmatrix}.
```

For every such $x,y$, each entry of $AB$ lies in the corresponding interval below. For example, the top-left entry is $x+1\in[2,3]$. The bottom-right entry is $2+2y\in[8,10]$ and reaches 10 when $y=4$.

```math
C=\begin{pmatrix}
{[2,3]} & {[3,4]} \\
{[5,6]} & {[8,10]}
\end{pmatrix}.
```

In Julia, ordinary interval matrix multiplication produces the candidate $C$.

```julia
using IntervalArithmetic, Intval2Lean

A = [interval(1, 2) interval(1)
     interval(2)    interval(3, 4)]
B = interval.([1 1; 1 2])
answer = A * B                         # computed by IntervalArithmetic.jl
p = product_proof(A, B, answer; name="SquareProduct")

verify(p)                              # returns true after Lean checks the proof
write_lean("SquareProduct.lean", p)
```

### The generated proof file

`SquareProduct.lean` is a 21-line, 864-byte Lean source file. It imports `Intval2Lean.Matrix` and defines the exact rational intervals for the inputs (`inputA`, `inputB`), the eight scalar products (`termBounds`) and the four output entries (`output`). Its final theorem reads as follows. [Complete generated file](examples/SquareProduct.lean)

```lean
def output : Boxes 2 2 :=
  ![![⟨2, 3⟩, ⟨3, 4⟩], ![⟨5, 6⟩, ⟨8, 10⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
#intval2lean_check result
#print axioms result
```

`Family inputA` means a real matrix with every entry in the corresponding input interval. The theorem therefore applies to every admissible pair of matrices.

To compile the generated proof into an importable Lean module, run

```sh
lake env lean -DwarningAsError=true -o SquareProduct.olean SquareProduct.lean
```

For other input languages, see the [MATLAB/INTLAB and C++/kv examples](docs/guide.md#use-results-from-another-language). To use a verified theorem from another Lean file, see the [Mathlib client example](examples/mathlib.jl).

## Why proof checking can be fast

Julia supplies the term bounds in advance. For the bottom-right entry it supplies $[2,2]$ for $2\cdot1$ and $[6,8]$ for $y\cdot2$. Lean checks both against the input endpoints and checks that $[2+6,2+8]$ lies in $[8,10]$. Tightening the upper endpoint to 9 would require $2+8\le9$, so the check fails. The precompiled lemma `enclosed_mul` turns these finite checks into a theorem over the reals. [Exact checks and soundness proof](Intval2Lean/Matrix.lean)

Repeated interval blocks can share one proof. If every term of a length-$n$ dot product belongs to $[l,u]$, its sum belongs to $[nl,nu]$. For a product of two constant interval blocks, Lean can apply this lemma once for the whole block, even though the real entries may vary independently. For sparse matrices, a zero block is handled by a single zero-product lemma. [Block product lemmas](Intval2Lean/Quad.lean)

Larger products can use shorter proofs. For an exact integer product, Julia can encode each row as one integer in a sufficiently large base. Lean checks the packed row identities and the digit bounds that make them imply equality in every column. In a recorded benchmark on the same $12\times16$ by $16\times10$ input, the v0.3 certificate took **14.71 s** to check (35,824 bytes) and the v0.4 packed certificate took **2.19 s** (2,755 bytes). These are medians of three fresh Lean invocations per version with dependencies prebuilt, excluding Julia generation. [Packing lemma](Intval2Lean/RadixProduct.lean) · [Benchmark inputs and timings](docs/guide.md#version-04-replay-measurements)

## Scope and verification

- **Matrix and scalar operations.** Check sums, products, right quotients, norms, determinants, interval functions and more. For a right quotient, the proof also establishes invertibility of every admissible divisor. [Operation signatures and hypotheses](docs/operations.md)
- **Numbered eigenvalues.** For a real symmetric pencil $Av=\lambda Bv$ of order $n$, the certificate proves $B\succ0$. To enclose the $k$th eigenvalue in $[l,u]$, it suffices to prove that at most $k-1$ eigenvalues lie below $l$ and at most $n-k$ above $u$, counting multiplicity. On the dense path Julia supplies factors for the shifted matrices $A-lB$ and $uB-A$. Lean checks residual bounds and signs to establish the two counts for every symmetric pair in the input boxes. [Worked pencil and inertia argument](docs/guide.md#certify-an-eigenvalue-by-number)
- **Large matrices.** In one v0.4 run on a structured tridiagonal pencil of order 50,000, Julia generated the certificate in 2.510 s and Lean verified $\lambda_{25000}\in[1.499999,1.500001]$ in 2.835 s with prebuilt dependencies. [Matrix family, hardware and benchmark command](docs/guide.md#version-04-replay-measurements)

[Operation reference](docs/operations.md) · [Worked examples and benchmarks](docs/guide.md) · [Slides (PDF)](docs/slides/intval2lean.pdf)
