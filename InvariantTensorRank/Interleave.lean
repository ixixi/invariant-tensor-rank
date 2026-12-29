module

public import InvariantTensorRank.Dual
public import Mathlib.Algebra.Field.ULift

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor Word
open scoped Classical

universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type}
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {n : ℕ} {K : Type*} [Field K]

def wordCount (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (n : ℕ) :=
  Fintype.card (∀ i, Sym (I i) n)

theorem wordCount_eq : wordCount I n = ∏ i, (Fintype.card (I i) + n - 1).choose n := by
  simp only [wordCount,Fintype.card_pi,profile_card]

theorem pad_apply (p : ∀ i, Sym (I i) n) (X : (∀ i, Content (p i)) → K)
    (y : ∀ i, Fin n → I i) :
    pad p X y = if h : (fun i => profile (y i)) = p then
      X (fun i => ⟨y i,congrFun h i⟩) else 0 := by
  split_ifs with h
  · exact congrFun (unpad p X) (fun i => ⟨y i,congrFun h i⟩)
  unfold pad localMap
  refine Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he : y i ≠ (x i).val := fun hh => hi ((congrArg profile hh).trans (x i).property)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right he)

theorem pad_cover [CharZero K] (p : ∀ i, Sym (I i) n)
    {S : Finset ((∀ i, Content (p i)) → ℚ)} {X : (∀ i, Content (p i)) → K}
    (hX : X ∈ rationalSpan K S) :
    pad p X ∈ rationalSpan K (S.image (pad p)) := by
  unfold rationalSpan at hX
  induction hX using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    have h : pad p (algebraMap ℚ K ∘ x) = algebraMap ℚ K ∘ pad p x := by
      funext z
      simp only [Function.comp_apply,pad_apply]
      split <;> simp
    rw [h]
    exact Submodule.subset_span ⟨_,Finset.mem_image_of_mem _ hx,rfl⟩
  | zero =>
    rw [show pad p (0 : (∀ i, Content (p i)) → K) = 0 by ext; simp [pad_apply]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show pad p (x+y) = pad p x + pad p y by ext; simp [pad_apply]; split <;> simp]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show pad p (c • x) = c • pad p x by ext; simp [pad_apply]]
    exact Submodule.smul_mem _ _ hx

theorem pad_sum (X : (∀ i, Fin n → I i) → K) :
    X = ∑ p : ∀ i, Sym (I i) n, pad p (pull X (fun _ x => x.val)) := by
  funext y
  rw [Finset.sum_apply,Fintype.sum_eq_single (fun i => profile (y i))]
  · simp [pad_apply,pull]
  intro p hp
  rw [pad_apply,dite_eq_right (Ne.symm hp)]

theorem word_lower (S : Finset ((∀ i, Fin n → I i) → K))
    (h : ∀ X : (∀ i, Fin n → I i) → K, Invariant X → asymptoticRank X ≤ 1 → X ∈ Submodule.span K (S : Set _)) :
    wordCount I n ≤ S.card := by
  let f := fun p : ∀ i, Sym (I i) n => pad p (fun _ => (1:K))
  have hm (p) : f p ∈ Submodule.span K (S : Set _) := by
    apply h _ (pad_invariant p (fun _ _ => rfl))
    refine (asymptotic_le_rank _).trans ?_
    rw [(pad_ranks _ _).1]
    exact_mod_cast (show rank (fun _ : ∀ i, Content (p i) => (1:K)) ≤ 1 from
      rank_le ⟨fun _ => 1,fun _ _ _ => 1,fun _ => by simp⟩)
  have hi : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have he := congrFun hc (fun i => rep (p i))
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,pad_apply,profile_rep,
      Pi.zero_apply] at he
    simpa using he
  have hl : Submodule.span K (Set.range f) ≤ Submodule.span K (S : Set _) :=
    Submodule.span_le.mpr (by rintro _ ⟨p,rfl⟩; exact hm p)
  exact (finrank_span_eq_card hi).symm.le.trans
    ((Submodule.finrank_mono hl).trans (finrank_span_finset_le_card _))

variable [Nonempty ι] (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable [∀ i, Nonempty (I i)]

theorem ordered_words :
    ∃ δ : ℕ → ℝ, decays δ ∧ ∃ l, ∀ n ≥ l,
      ∃ B : OrderedBasis (fun i => Fin n → I i), (∀ j, rank (B j) = 1) ∧
        ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin n → I i) → K),
          Invariant X → nearPrefix B (wordCount I n) (δ n) X := by
  refine diagonal_rate (fun n ε =>
    ∃ B : OrderedBasis (fun i => Fin n → I i), (∀ j, rank (B j) = 1) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin n → I i) → K),
        Invariant X → nearPrefix B (wordCount I n) ε X) ?_
  intro ε hε
  obtain ⟨l,k,h⟩ := common_layers.{u} I hε
  refine ⟨l,fun n hn => ?_⟩
  choose T hm hp hc hg using h n hn
  let S := fun j => Finset.univ.biUnion fun p => (T p j).image (pad p)
  have mono : Monotone S := by
    intro j a hja x hx
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.image_mono _ (hm p hja) hx⟩
  have pure (j) : ∀ y ∈ S j, rank y = 1 := by
    intro y hy
    obtain ⟨p,_,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (pad_ranks _ _).1.trans (hp p j x hx)
  have card (r) : ((S (stage k r)).card : ℝ) ≤ wordCount I n * ((2:ℝ)^r)^(1+ε) := by
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    simpa only [Finset.card_univ,nsmul_eq_mul,wordCount] using
      (Finset.sum_le_card_nsmul Finset.univ
        (fun p => (((T p (stage k r)).image (pad p)).card : ℝ)) (((2:ℝ)^r)^(1+ε))
        (fun p _ => (Nat.cast_le.mpr Finset.card_image_le).trans (hc p r)))
  obtain ⟨B,hB,he⟩ := ordered_from_layers.{u} hε k _ S mono pure card
  refine ⟨B,hB,fun K _ _ X hX => he K X (fun r hr => ?_)⟩
  rw [pad_sum X]
  refine Submodule.sum_mem _ fun p _ => rationalSpan_mono K
    (Finset.subset_biUnion_of_mem _ (Finset.mem_univ p))
    (pad_cover p (hg p K _ ?_ r ((asymptotic_pull X _).trans_lt hr)))
  exact fun σ x => hX σ (fun i => (x i).val)

/-- At threshold one, the number of content tuples is attained and necessary. -/
theorem word_optimal :
    ∃ l, ∀ n ≥ l, ∃ S : Finset ((∀ i, Fin n → I i) → ℚ), S.card = wordCount I n ∧
      (∀ Y ∈ S, rank Y = 1) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin n → I i) → K),
        Invariant X → asymptoticRank X ≤ 1 → X ∈ rationalSpan K S := by
  obtain ⟨δ,hd,l,h⟩ := ordered_words.{u} I
  refine ⟨l,fun n hn => ?_⟩
  obtain ⟨B,hB,he⟩ := h n hn
  let S := initial B (wordCount I n)
  have hs (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin n → I i) → K)
      (hX : Invariant X) (hx : asymptoticRank X ≤ 1) : X ∈ rationalSpan K S := by
    obtain ⟨m,hm,_,hc⟩ := he K X hX
    have hle : m ≤ wordCount I n := by
      have hit := Real.rpow_le_rpow (asymptotic_nonneg X) hx (add_nonneg zero_le_one (hd.1 n).le)
      rw [Real.one_rpow] at hit
      apply Nat.cast_le (α := ℝ) |>.mp
      exact hc.trans (mul_le_of_le_one_right (by positivity) hit)
    exact rationalSpan_mono K (Finset.image_mono B (Finset.monotone_filter_right _
      (fun _ _ hh => hh.trans_le hle))) hm
  refine ⟨S,le_antisymm (initial_card B _) ?_,?_,hs⟩
  · let K := ULift.{u} ℚ
    let _ : CharZero K := ⟨fun a b h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩
    let T := S.image fun X => algebraMap ℚ K ∘ X
    refine (word_lower T (fun X hX hx => ?_)).trans Finset.card_image_le
    unfold T
    rw [Finset.coe_image]
    exact hs K X hX hx
  · intro Y hY
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hY
    exact hB j

end InvariantTensorRank
