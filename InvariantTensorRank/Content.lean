module

public import InvariantTensorRank.Restriction

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Word

variable {A : Type*} {n : ℕ}

abbrev Content (p : Sym A n) := {x : Fin n → A // profile x = p}

def act (p : Sym A n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Content p) where
  toFun x := ⟨x.val ∘ σ, (profile_perm _ _).trans x.property⟩
  invFun x := ⟨x.val ∘ σ.symm, (profile_perm _ _).trans x.property⟩
  left_inv x := Subtype.ext (by funext; simp)
  right_inv x := Subtype.ext (by funext; simp)

end Word
namespace Tensor
open Word

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {I : ι → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable (p : ∀ i, Sym (I i) n)

def contentInvariant (X : (∀ i, Content (p i)) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : ∀ i, Content (p i)),
    X (fun i => act _ σ (x i)) = X x

/-- Include the prescribed-content coordinates in the full word space. -/
def pad (X : (∀ i, Content (p i)) → K) : (∀ i, Fin n → I i) → K :=
  localMap X (fun _ y x => if y = x.val then 1 else 0)

theorem unpad (X : (∀ i, Content (p i)) → K) :
    pull (pad p X) (J := fun i => Content (p i)) (fun _ x => x.val) = X := by
  funext x
  simp [pull,pad,localMap,Finset.prod_boole,Subtype.val_inj,← funext_iff]

theorem pad_ranks (X : (∀ i, Content (p i)) → K) :
    rank (pad p X) = rank X ∧ asymptoticRank (pad p X) = asymptoticRank X := by
  have h := unpad p X
  exact ⟨le_antisymm (localMap_rank _ _) ((congrArg rank h.symm).le.trans (rank_pull _ _)),
    le_antisymm (localMap_asymptotic _ _)
      ((congrArg asymptoticRank h.symm).le.trans (asymptotic_pull _ _))⟩

theorem pad_invariant {X : (∀ i, Content (p i)) → K} (hX : contentInvariant p X) :
    Invariant (pad p X) := by
  intro σ y
  symm
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun i => act (p i) σ)) _ _ fun x => ?_
  change X x * _ = X (fun i => act _ σ (x i)) * _
  rw [hX]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (fun j => y i (σ j)) = (act _ σ (x i)).val ↔ y i = (x i).val :=
    ⟨fun e => funext fun j => by
      have h' : y i (σ (σ.symm j)) = (x i).val (σ (σ.symm j)) := congrFun e _
      simpa using h',fun e => by rw [e]; rfl⟩
  exact if_congr h.symm rfl rfl

end Tensor

open Tensor Word
universe u v w
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- The exponential-growth regime, uniformly in the field and the content. -/
theorem dense (I : ι → Type v) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (K : Type u) [Field K] [CharZero K] (N : ℕ), N₀ ≤ N →
      ∀ (p : ∀ i, Sym (I i) N) (X : (∀ i, Content (p i)) → K), contentInvariant p X →
        2 ^ (c * N) ≤ asymptoticRank X → (rank X : ℝ) ≤ asymptoticRank X ^ (1 + ε) := by
  obtain ⟨k,hk⟩ := uniform.{u} I (show 0 < c*ε by positivity)
  refine ⟨k,fun K _ _ N hN p X hX ha => ?_⟩
  have h := hk K N hN _ (pad_invariant p hX)
  rw [(pad_ranks p X).1,(pad_ranks p X).2] at h
  have hpos : 0 < asymptoticRank X := lt_of_lt_of_le (by positivity) ha
  rw [Real.rpow_add hpos,Real.rpow_one,mul_comm]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hpos.le
  rw [show c*ε*N = c*N*ε by ring,Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) ha hε.le

/-- Transfer a relative bound to tensors on arbitrary subspaces, given
in coordinates by injective linear maps on the individual legs. -/
theorem subspace_transfer {K : Type u} [Field K] {N : ℕ}
    {I : ι → Type v} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p : ∀ i, Sym (I i) N) {ε : ℝ}
    (h : ∀ X : (∀ i, Content (p i)) → K, contentInvariant p X →
      (rank X : ℝ) ≤ asymptoticRank X ^ (1 + ε))
    {B : ι → Type*} [∀ i, Fintype (B i)] (X : (∀ i, B i) → K)
    (L : ∀ i, (B i → K) →ₗ[K] (Content (p i) → K))
    (hL : ∀ i, Function.Injective (L i)) (hX : contentInvariant p (induce X L)) :
    (rank X : ℝ) ≤ asymptoticRank X ^ (1 + ε) := by
  obtain ⟨hr,ha⟩ := embedding X L hL
  rw [← hr,← ha]
  exact h _ hX

end InvariantTensorRank
