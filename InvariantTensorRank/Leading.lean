module

public import InvariantTensorRank.FixedGraph
public import InvariantTensorRank.Envelope

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {ι K J : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)]

theorem sum_bound (s : Finset J) (X : J → (∀ i, I i) → K) {z : ℝ} (hz : 1 ≤ z)
    (h : ∀ j ∈ s, asymptoticRank (X j) ≤ z) :
    asymptoticRank (∑ j ∈ s, X j) ≤ s.card * z := by
  rw [← Finset.sum_attach]
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := ε / (s.card + (1:ℝ))
  have hd : 0 < d := by unfold d; positivity
  refine (asymptotic_sum (fun j : s => X j.val) (hz.trans (le_add_of_nonneg_right hd.le))
    (fun j => (h j j.property).trans_lt (lt_add_of_pos_right _ hd))).trans ?_
  rw [Fintype.card_coe,mul_add]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_right (show (s.card:ℝ) ≤ s.card+1 by linarith) hd.le).trans_eq
    (mul_div_cancel₀ ε (by positivity))


theorem span_bound [Fintype J] (Y : (∀ i, I i) → K) (C : J → (∀ i, I i) → K)
    (hy : Y ∈ Submodule.span K (Set.range C)) {z : ℝ} (hz : 1 ≤ z)
    (hc : ∀ j, asymptoticRank (C j) ≤ z) :
    asymptoticRank Y ≤ Fintype.card J * z := by
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy
  rw [← he,← Finset.card_univ]
  exact sum_bound Finset.univ _ hz (fun j _ => (asymptotic_smul _ _).trans (hc j))

end Tensor
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {K : Type*} [Field K]
variable {ι Q H : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Q]
variable [Fintype H] [DecidableEq H]
variable {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K}
variable {m : (∀ i, I i) → ℕ} {u B : ℕ} (d : Q)

theorem sharing_pos (K : Type*) [Field K] (h : shared z (M := Tickets m) Sigma.fst) :
    1 ≤ asymptoticRank (sharing d z K m) := by
  apply one_le_asymptotic
  intro hz
  have h' : ∀ j : Tickets m, ∃ i, active z (M := Tickets m) Sigma.fst j i :=
    fun j => by obtain ⟨i,hi,_⟩ := h j (Classical.arbitrary ι); exact ⟨i,hi⟩
  have hv := broadcast_value (K := K) d _ h'
    (fun i => view d (active z (M := Tickets m) Sigma.fst) i (fun _ : Tickets m => d))
  rw [ite_eq_left ⟨fun _ => d,rfl⟩] at hv
  exact one_ne_zero (hv.symm.trans (congrFun hz _))

end Requests
end InvariantTensorRank
