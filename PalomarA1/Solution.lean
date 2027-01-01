module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
import InvariantTensorRank.Coordinates
import InvariantTensorRank.BlockCoordinates
import InvariantTensorRank.Relative
import InvariantTensorRank.Witness

/-! # One ordered rank-one basis for every rank threshold

A tensor has one word on each leg. We permute the positions of all words
simultaneously. For long words with fixed letter counts, a single ordering
of a rational rank-one basis suffices for all invariant tensors. The
asymptotic rank of the input controls how many basis vectors it uses,
uniformly over fields of characteristic zero.

Allowing every letter count costs a factor equal to the number of tuples of
counts. This factor is necessary even to span the inputs of asymptotic rank
at most one. For individual inputs there is a different uniform comparison,
with a subexponential loss in the length of the words.
-/

@[expose] public section
noncomputable section
namespace PalomarA1
open scoped Classical
universe u v
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]
variable {I : ι → Type v} [∀ i, Fintype (I i)]

/-- Tensor rank over K. The coordinate expansion witnesses that a finite
decomposition exists. Each summand is a scalar times a product over the legs. -/
def rank (X : (∀ i, I i) → K) : ℕ := by
  let P := fun r : ℕ => ∃ (a : Fin r → K) (f : Fin r → ∀ i, I i → K),
    ∀ x, X x = ∑ j, a j * ∏ i, f j i (x i)
  refine Nat.find (p := P) ?_
  let e := Fintype.equivFin (∀ i, I i)
  refine ⟨_, fun j => X (e.symm j), fun j i t => if t = e.symm j i then 1 else 0, ?_⟩
  intro x
  have h : X x = ∑ y, X y * ∏ i, if x i = y i then 1 else 0 := by
    simp [Finset.prod_boole, ← funext_iff]
  refine h.trans ?_
  exact Fintype.sum_equiv e _ _ (by intro j; simp)

/-- The Kronecker power groups the copies separately on each leg. -/
def power (X : (∀ i, I i) → K) (m : ℕ) : (∀ i, Fin m → I i) → K :=
  fun x => ∏ j, X fun i => x i j

/-- The infimum of the m-th roots of the ranks for m = 1, 2, ... .
The index sets and input remain fixed while taking these powers. -/
def asymptoticRank (X : (∀ i, I i) → K) : ℝ :=
  ⨅ n : ℕ, (rank (power X (n + 1)) : ℝ) ^ ((↑(n+1 : ℕ) : ℝ)⁻¹)

/-- The tensor obtained by applying the indicated linear maps to the legs. -/
def transform {J : ι → Type} (X : (∀ i, I i) → K)
    (L : ∀ i, (I i → K) →ₗ[K] (J i → K)) : (∀ i, J i) → K :=
  fun y => ∑ x, X x * ∏ i, L i (Pi.single (x i) 1) (y i)

variable {n : ℕ} {A : ι → Type}

/-- Invariance under a common permutation of the positions. -/
def Invariant (X : (∀ i, Fin n → A i) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : ∀ i, Fin n → A i), X (fun i j => x i (σ j)) = X x

/-- Words with prescribed content p. A content is an unordered multiset of n letters. -/
abbrev Words {D : Type} (p : Sym D n) :=
  {x : Fin n → D // (⟨Finset.univ.val.map x, by simp⟩ : Sym D n) = p}

/-- Invariance on a product of prescribed-content classes. -/
def OnContents (p : ∀ i, Sym (A i) n) (X : (∀ i, Words (p i)) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x y : ∀ i, Words (p i)),
    (∀ i, (y i).val = (x i).val ∘ σ) → X y = X x

/-- The K-span after applying the canonical embedding of the rationals entrywise. -/
def rationalSpan (K : Type u) [Field K] [CharZero K] (S : Finset ((∀ i, A i) → ℚ)) :
    Submodule K ((∀ i, A i) → K) :=
  Submodule.span K ((fun Y => algebraMap ℚ K ∘ Y) '' (S : Set ((∀ i, A i) → ℚ)))

variable [∀ i, Fintype (A i)]

/-- An ordered basis of the full ambient space over the rationals. -/
abbrev OrderedBasis (A : ι → Type) [∀ i, Fintype (A i)] :=
  Module.Basis (Fin (Fintype.card (∀ i, A i))) ℚ ((∀ i, A i) → ℚ)

/-- The j-th coordinate after scalar extension. The coefficients are the
rational j-th coordinates of the unit vectors in the ambient space. -/
def coord [CharZero K] (B : OrderedBasis A) (j : Fin (Fintype.card (∀ i, A i))) :
    ((∀ i, A i) → K) →ₗ[K] K :=
  ∑ a, (algebraMap ℚ K (B.equivFun (fun x => if a = x then 1 else 0) j)) •
    (LinearMap.proj a)

/-- For each real threshold t above the input's asymptotic rank, the
expansion uses at most the first floor(q t^(1+d)) basis vectors.
The one-based index of a coordinate is j.val + 1. -/
def Prefix [CharZero K] (B : OrderedBasis A) (q : ℕ) (d : ℝ) (X : (∀ i, A i) → K) : Prop :=
  ∀ t : ℝ, asymptoticRank X ≤ t →
    X = (∑ j, coord B j X • (algebraMap ℚ K ∘ B j)) ∧
    ∀ j : Fin (Fintype.card (∀ i, A i)), (q:ℝ) * t ^ (1 + d) < (j.val:ℝ)+1 →
      coord B j X = 0

/-- A positive sequence tending to zero. -/
def Decays (δ : ℕ → ℝ) : Prop :=
  (∀ n, 0 < δ n) ∧ ∀ ε : ℝ, 0 < ε → ∃ l, ∀ n ≥ l, δ n ≤ ε

variable (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The number of content tuples, choosing the multiset separately on each leg. -/
def contentCount (n : ℕ) := Fintype.card (∀ i, Sym (A i) n)

private theorem rank_transfer {J : ι → Type} [∀ i, Fintype (J i)]
    (X : (∀ i, J i) → ℚ) (h : InvariantTensorRank.Tensor.rank X = 1) : rank X = 1 := h

private theorem coord_transfer {J : ι → Type} [∀ i, Fintype (J i)] [CharZero K]
    {B : OrderedBasis J} {q : ℕ} {d : ℝ} {X : (∀ i, J i) → K}
    (hd : 0 < d) (h : InvariantTensorRank.nearPrefix B q d X) : Prefix B q d X :=
  fun t ht => (InvariantTensorRank.prefix_coordinates hd h t ht).2

omit [Field K] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
private theorem toContent (p : ∀ i, Sym (A i) n) {X : (∀ i, Words (p i)) → K}
    (h : OnContents p X) : InvariantTensorRank.Tensor.contentInvariant p X :=
  fun σ x => h σ x (fun i => InvariantTensorRank.Word.act _ σ (x i)) (fun _ => rfl)

-- A content class can be enumerated from either presentation of its subtype.
-- Identify the Fintype instances once before forming the coordinate spaces.
private theorem order_transfer (J : ι → Type) (i₁ i₂ : ∀ i, Fintype (J i))
    (P Q : ∀ (F : Type u) [Field F] [CharZero F], ((∀ i, J i) → F) → Prop)
    {q : ℕ} {d : ℝ} (hd : 0 < d)
    (pq : ∀ (F : Type u) [Field F] [CharZero F] (X : (∀ i, J i) → F), P F X → Q F X)
    (h : letI := i₁
      ∃ B : InvariantTensorRank.OrderedBasis J,
      (∀ j, InvariantTensorRank.Tensor.rank (B j) = 1) ∧
      ∀ (F : Type u) [Field F] [CharZero F] (X : (∀ i, J i) → F),
        Q F X → InvariantTensorRank.nearPrefix B q d X) :
    letI := i₂
    ∃ B : OrderedBasis J, (∀ j, rank (B j) = 1) ∧
      ∀ (F : Type u) [Field F] [CharZero F] (X : (∀ i, J i) → F),
        P F X → Prefix B q d X := by
  cases Subsingleton.elim i₁ i₂
  let := i₁
  obtain ⟨B, hB, hX⟩ := h
  exact ⟨B, fun j => rank_transfer (B j) (hB j), fun F _ _ X hi =>
    coord_transfer hd (hX F X (pq F X hi))⟩

variable [Nonempty ι] [∀ i, Nonempty (A i)]

/-- With fixed contents, one basis works for every field, tensor and threshold.
The sequence of exponents is chosen before even the contents. -/
theorem ordered_content :
    ∃ δ : ℕ → ℝ, Decays δ ∧ ∃ l, ∀ n ≥ l, ∀ p : ∀ i, Sym (A i) n,
      ∃ B : OrderedBasis (fun i => Words (p i)), (∀ j, rank (B j) = 1) ∧
        ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Words (p i)) → K),
          OnContents p X → Prefix B 1 (δ n) X := by
  obtain ⟨δ, hd, l, h⟩ := InvariantTensorRank.ordered_content.{u} A
  refine ⟨δ, hd, l, fun n hn p => ?_⟩
  exact order_transfer (fun i => Words (p i))
    (fun i => (inferInstance : Fintype (InvariantTensorRank.Word.Content (p i))))
    (fun i => (inferInstance : Fintype (Words (p i))))
    (fun _ _ _ X => OnContents p X)
    (fun _ _ _ X => InvariantTensorRank.Tensor.contentInvariant p X)
    (q := 1) (hd.1 n) (fun _ _ _ _ hi => toContent A p hi) (h n hn p)

/-- For full words, the number of content tuples multiplies the prefix length. -/
theorem ordered_words :
    ∃ δ : ℕ → ℝ, Decays δ ∧ ∃ l, ∀ n ≥ l,
      ∃ B : OrderedBasis (fun i => Fin n → A i), (∀ j, rank (B j) = 1) ∧
        ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin n → A i) → K),
          Invariant X → Prefix B (contentCount A n) (δ n) X := by
  obtain ⟨δ, hd, l, h⟩ := InvariantTensorRank.ordered_words.{u} A
  refine ⟨δ, hd, l, fun n hn => ?_⟩
  exact order_transfer (fun i => Fin n → A i) inferInstance inferInstance
    (fun _ _ _ X => Invariant X)
    (fun _ _ _ X => InvariantTensorRank.Tensor.Invariant X)
    (q := contentCount A n) (hd.1 n) (fun _ _ _ _ hi => hi) (h n hn)

/-- At threshold one, even arbitrary spanning sets over a single field must
have at least as many members as there are content tuples. This holds at
every length. For all large lengths a rational rank-one set of exactly this
size works over every field of characteristic zero. -/
theorem optimal_count :
    (∀ n : ℕ, contentCount A n = ∏ i, (Fintype.card (A i) + n - 1).choose n) ∧
    (∀ (n : ℕ) (K : Type u) [Field K] (S : Finset ((∀ i, Fin n → A i) → K)),
      (∀ X : (∀ i, Fin n → A i) → K, Invariant X → asymptoticRank X ≤ 1 →
        X ∈ Submodule.span K (S : Set _)) → contentCount A n ≤ S.card) ∧
    ∃ l, ∀ n ≥ l, ∃ S : Finset ((∀ i, Fin n → A i) → ℚ), S.card = contentCount A n ∧
      (∀ Y ∈ S, rank Y = 1) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin n → A i) → K),
        Invariant X → asymptoticRank X ≤ 1 → X ∈ rationalSpan K S := by
  exact ⟨fun _ => InvariantTensorRank.wordCount_eq,
    fun _ _ _ S h => InvariantTensorRank.word_lower S h, InvariantTensorRank.word_optimal A⟩

/-- Prescribing contents gives a relative rank bound for the tensor itself. -/
theorem relative {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ), l ≤ n →
      ∀ (p : ∀ i, Sym (A i) n) (X : (∀ i, Words (p i)) → K), OnContents p X →
        (rank X : ℝ) ≤ asymptoticRank X ^ (1 + ε) := by
  obtain ⟨l, h⟩ := InvariantTensorRank.relative.{u} A hε
  exact ⟨l, fun K _ _ n hn p X hX => h K n hn p X (toContent A p hX)⟩

/-- The same inequality holds before any injective maps into these spaces,
provided the image is invariant. -/
theorem relative_subspaces {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ), l ≤ n →
      ∀ (p : ∀ i, Sym (A i) n) (J : ι → Type v) [∀ i, Fintype (J i)] (X : (∀ i, J i) → K)
        (L : ∀ i, (J i → K) →ₗ[K] (Words (p i) → K)), (∀ i, Function.Injective (L i)) →
        OnContents p (transform X L) → (rank X : ℝ) ≤ asymptoticRank X ^ (1 + ε) := by
  obtain ⟨l, h⟩ := InvariantTensorRank.relative_subspaces.{u,v} A hε
  exact ⟨l, fun K _ _ n hn p J _ X L hL hX =>
    h K n hn p J X L hL (toContent A p hX)⟩

omit [∀ i, DecidableEq (A i)] [Nonempty ι] [∀ i, Nonempty (A i)] in
/-- On full words the comparison allows a subexponential loss. The same
starting length gives the bound on the roots of ranks of powers. -/
theorem uniform_and_powers {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ), l ≤ n →
      (∀ X : (∀ i, Fin n → A i) → K, Invariant X →
        (rank X : ℝ) ≤ 2 ^ (ε * n) * asymptoticRank X) ∧
      ∀ T : (∀ i, A i) → K, (rank (power T n) : ℝ) ^ ((n:ℝ)⁻¹) ≤
        2 ^ ε * asymptoticRank T := by
  exact InvariantTensorRank.uniform_and_powers A hε

omit [∀ i, DecidableEq (A i)] [Nonempty ι] [∀ i, Nonempty (A i)] in
/-- For each length and threshold, a common rational rank-one spanning
family exists. Here p is the dimension of the invariant subspace. -/
theorem common_generators :
    ∃ c : ℕ → ℕ, (∀ n : ℕ, 1 ≤ c n ∧ ∀ t : ℝ, 1 ≤ t →
      ∃ S : Finset ((∀ i, Fin n → A i) → ℚ),
        (let p := (Fintype.card (∀ i, A i) + n - 1).choose n
         (S.card : ℝ) ≤ (p : ℝ)^2 * c n * t) ∧
        (∀ Y ∈ S, rank Y = 1) ∧
        ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin n → A i) → K),
          Invariant X → asymptoticRank X ≤ t → X ∈ rationalSpan K S) ∧
      ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, ∀ n ≥ l, (c n : ℝ) ≤ 2 ^ (ε * n) := by
  exact InvariantTensorRank.all_lengths A

/-- The individual relative bound fails for full binary words at every
positive length, even with three legs. -/
theorem binary_witness (K : Type u) [Field K] [CharZero K] (n : ℕ) (hn : 0 < n) :
    ∃ X : (Fin 3 → Fin n → Bool) → K, Invariant X ∧ rank X = 3 ∧
      asymptoticRank X = 2 ∧ asymptoticRank X ^ (1 + (1:ℝ)/2) < rank X := by
  exact ⟨_, InvariantTensorRank.Witness.word_witness K n hn⟩

end PalomarA1
