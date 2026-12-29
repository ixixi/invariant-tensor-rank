module

public import InvariantTensorRank.UnlabelledProfile

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {K : Type*} [Field K]
variable {ι Q M : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Q] [Fintype M]
variable {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K}
variable {m : (∀ i, I i) → ℕ} {u B t : ℕ}

omit [Nonempty ι] in
theorem broadcast_upper [DecidableEq M] (K : Type*) [Field K] (d : Q) (w : M → ι → Prop) :
    rank (broadcast d w K) ≤ (Fintype.card Q)^Fintype.card M := by
  rw [← Fintype.card_fun]
  refine Tensor.rank_le (of_family _ (fun _ : M → Q => 1)
    (fun y i x => if view d w i y = x then 1 else 0) ?_)
  intro x
  refine Finset.sum_congr (by ext; simp) fun y _ => ?_
  simp only [one_mul,Finset.prod_boole,Finset.mem_univ,true_implies,funext_iff]

def rate (z : ∀ i, I i) (K : Type*) [Field K] (m : (∀ i, I i) → ℕ) :=
  asymptoticRank (sharing false z K m)

theorem rate_bounds (K : Type*) [Field K] (h : shared z (M := Tickets m) Sigma.fst) :
    1 ≤ rate z K m ∧ rate z K m ≤ 2 ^ (∑ j, m j) ∧
      2 ^ ((∑ j, m j)*2) ≤ rate z K m ^ Fintype.card ι := by
  refine ⟨sharing_pos false K h, (asymptotic_le_rank _).trans ?_,?_⟩
  · simpa only [rate,sharing,ticket_count,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (broadcast_upper K false (active z (M := Tickets m) Sigma.fst))
  · simpa only [rate,sharing,ticket_count,Fintype.card_bool,Nat.cast_ofNat] using
      broadcast_volume_double K false (active z (M := Tickets m) Sigma.fst) h

end Requests
end InvariantTensorRank
