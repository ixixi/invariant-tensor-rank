module

public import InvariantTensorRank.Encoding

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {K : Type*} [Field K] {ι Γ Q H : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
variable [Fintype Q] [Fintype H] [DecidableEq H]
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] {n : ℕ}
variable (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)

def summary (m : Γ → ℕ) (a : Tickets m → H) (j : Γ) : Sym H (m j) :=
  profile (fun k => a ⟨j,k⟩)

def canonical (m : Γ → ℕ) (b : ∀ j, Sym H (m j)) (e : Tickets m) : H :=
  rep (b e.1) e.2

omit [Fintype Γ] [DecidableEq Γ] [Fintype H] [DecidableEq H] in
theorem summary_perm (m : Γ → ℕ) (a : Tickets m → H) :
    ∃ σ : Perm (Tickets m), canonical m (summary m a) = a ∘ σ ∧ ∀ j, (σ j).1 = j.1 := by
  choose τ hτ using fun j => perm_of_profile (x := rep (summary m a j))
    (y := fun k => a ⟨j,k⟩) (profile_rep _)
  exact ⟨sigmaCongrRight τ, funext (fun j => (congrFun (hτ j.1) j.2).symm), fun _ => rfl⟩

theorem summary_card (m : Γ → ℕ) :
    Fintype.card (∀ j, Sym H (m j)) ≤ 2 ^ (Fintype.card Γ * Fintype.card H + ∑ j, m j) := by
  rw [Fintype.card_pi]
  have he : Fintype.card Γ * Fintype.card H + ∑ j, m j =
      ∑ j, (Fintype.card H + m j) := by simp [Finset.sum_add_distrib]
  rw [he,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [profile_card]
  exact (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

omit [∀ i, DecidableEq (I i)] [Fintype H] [DecidableEq H] in
theorem canonical_piece (m : (∀ i, I i) → ℕ)
    (e : Fin n ↪ H × Q) (a : Tickets m → H) :
    piece p z Sigma.fst K e a =
      piece p z Sigma.fst K e (canonical m (summary m a)) := by
  obtain ⟨σ,hσ,he⟩ := summary_perm m a
  rw [hσ,piece_perm p z _ e _ _ he]

theorem diagram_upper [Nonempty ι] (m : (∀ i, I i) → ℕ)
    (h : shared z (M := Tickets m) Sigma.fst) (d : Q) (e : Fin n ↪ H × Q) :
    (rank (diagram p z K m) : ℝ) ≤
      2 ^ (Fintype.card (∀ i, I i) * Fintype.card H + ∑ j, m j) *
        rank (broadcast d (active z (M := Tickets m) Sigma.fst) K) := by
  let B := ∀ j, Sym H (m j)
  let C := fun b : B => piece p z Sigma.fst K e (canonical m b)
  have hspan : diagram p z K m ∈ Submodule.span K (Set.range C) := by
    rw [diagram,piece_sum p z Sigma.fst h e]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact Submodule.subset_span ⟨summary m a,(canonical_piece p z m e a).symm⟩
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hspan
  let D := fun b : B => c b • C b
  let R := rank (broadcast d (active z (M := Tickets m) Sigma.fst) K)
  have hb (b : B) : rank (D b) ≤ R :=
    (rank_smul (C b) _).trans (piece_rank p z _ e d _).1
  rw [← he]
  refine (rank_sum_le _ D (R : ℝ) (fun b _ => Nat.cast_le.mpr (hb b))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Finset.card_univ]
  exact_mod_cast summary_card (H := H) m

end Requests
end InvariantTensorRank
