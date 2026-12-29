module

public import InvariantTensorRank.AllLengths

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I J B : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (B i)]

/-- Independent linear transformations, written by their matrix coefficients. -/
def localMap (X : (∀ i, I i) → K) (f : ∀ i, J i → I i → K) (y : ∀ i, J i) : K :=
  ∑ x, X x * ∏ i, f i (y i) (x i)

theorem localMap_rank (X : (∀ i, I i) → K) (f : ∀ i, J i → I i → K) :
    rank (localMap X f) ≤ rank X := by
  obtain ⟨a,u,h⟩ := rank_spec X
  refine rank_le ⟨a,fun j i y => ∑ x, u j i x * f i y x,fun y => ?_⟩
  simp only [localMap,h,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.prod_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.prod_mul_distrib,mul_assoc]

omit [∀ i, Fintype (J i)] in
theorem power_localMap (X : (∀ i, I i) → K) (f : ∀ i, J i → I i → K) (m : ℕ) :
    power (localMap X f) m =
      localMap (power X m) (J := fun i => Fin m → J i) (fun i y x => ∏ j, f i (y j) (x j)) := by
  let e : (Fin m → ∀ i, I i) ≃ (∀ i, Fin m → I i) :=
    ⟨fun x i j => x j i,fun x j i => x i j,fun _ => rfl,fun _ => rfl⟩
  funext y
  simp only [power, localMap]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_comm (f := fun j i => f i (y i j) (x j i))]
  rfl

theorem localMap_asymptotic (X : (∀ i, I i) → K) (f : ∀ i, J i → I i → K) :
    asymptoticRank (localMap X f) ≤ asymptoticRank X := by
  refine ciInf_mono (root_bdd _) fun n => Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [power_localMap]
  exact Nat.cast_le.mpr (localMap_rank _ _)

omit [∀ i, Fintype (B i)] in
theorem localMap_comp (X : (∀ i, I i) → K) (f : ∀ i, J i → I i → K) (g : ∀ i, B i → J i → K) :
    localMap (localMap X f) g =
      localMap X (fun i z x => ∑ y, f i y x * g i z y) := by
  funext z
  simp only [localMap,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Finset.prod_mul_distrib,mul_assoc]

/-- The coordinate action of a tuple of linear maps on a tensor. -/
def induce (X : (∀ i, I i) → K) (L : ∀ i, (I i → K) →ₗ[K] (J i → K)) :
    (∀ i, J i) → K := by
  classical
  exact localMap X (fun i y x => L i (Pi.single x 1) y)

omit [∀ i, Fintype (B i)] in
theorem induce_comp (X : (∀ i, I i) → K) (L : ∀ i, (I i → K) →ₗ[K] (J i → K))
    (M : ∀ i, (J i → K) →ₗ[K] (B i → K)) :
    induce (induce X L) M = induce X (fun i => (M i).comp (L i)) := by
  classical
  unfold induce
  rw [localMap_comp]
  congr 1
  funext i z x
  let v : J i → K := L i (Pi.single x 1)
  have hv : (∑ y, v y • (Pi.single y 1 : J i → K)) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg (fun t => M i t z) hv
  simpa only [v,LinearMap.comp_apply,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] using h

theorem induce_id (X : (∀ i, I i) → K) :
    induce X (J := I) (fun _ => LinearMap.id) = X := by
  classical
  funext x
  simp [induce,localMap,Pi.single_apply,Finset.prod_boole,← funext_iff]

theorem embedding (X : (∀ i, I i) → K) (L : ∀ i, (I i → K) →ₗ[K] (J i → K))
    (h : ∀ i, Function.Injective (L i)) :
    rank (induce X L) = rank X ∧ asymptoticRank (induce X L) = asymptoticRank X := by
  choose M hM using fun i => (L i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (h i))
  have he : induce (induce X L) M = X := by simp only [induce_comp,hM,induce_id]
  constructor
  · exact le_antisymm (localMap_rank _ _) ((congrArg rank he.symm).le.trans (localMap_rank _ _))
  · exact le_antisymm (localMap_asymptotic _ _)
      ((congrArg asymptoticRank he.symm).le.trans (localMap_asymptotic _ _))

end Tensor
end InvariantTensorRank
