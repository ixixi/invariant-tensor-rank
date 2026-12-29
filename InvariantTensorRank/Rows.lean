module

public import InvariantTensorRank.Content

@[expose] public section
noncomputable section
namespace InvariantTensorRank

variable {K A : Type*} [Field K] [Fintype A]

theorem cardinal_of_samples {B : Type*} [Fintype B] [DecidableEq B]
    (W : Submodule K (A → K)) (f : B → A) (w : B → A → K)
    (h : ∀ b, w b ∈ W) (he : ∀ a b, w a (f b) = if b = a then 1 else 0) :
    Fintype.card B ≤ Module.finrank K W := by
  let L : W →ₗ[K] (B → K) := LinearMap.pi fun b => (LinearMap.proj (f b)).comp W.subtype
  have hs : Function.Surjective L := by
    intro x
    let y := ∑ b, x b • w b
    refine ⟨⟨y,W.sum_mem (fun b _ => W.smul_mem _ (h b))⟩,?_⟩
    funext b
    change y (f b) = x b
    simp [y,Finset.sum_apply,he]
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective hs

namespace Tensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)]

def row (X : (∀ i, I i) → K) (i : ι) (x : ∀ i, I i) (t : I i) : K :=
  X (Function.update x i t)

def rows (X : (∀ i, I i) → K) (i : ι) : Submodule K (I i → K) :=
  Submodule.span K (Set.range (row X i))

theorem rows_rank (X : (∀ i, I i) → K) (i : ι) :
    Module.finrank K (rows X i) ≤ rank X := by
  obtain ⟨a,u,h⟩ := rank_spec X
  let W := Submodule.span K (Set.range fun j => u j i)
  have hW : rows X i ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    let b := fun j => a j * ∏ k ∈ Finset.univ.erase i, u j k (x k)
    have he : row X i x = ∑ j, b j • u j i := by
      funext t
      simp only [row,h,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self,mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [he]
    exact W.sum_mem fun j _ => W.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  exact (Submodule.finrank_mono hW).trans
    ((finrank_range_le_card (R := K) (fun j => u j i)).trans_eq (Fintype.card_fin _))

omit [Fintype ι] [∀ i, Fintype (I i)] in
theorem power_rows (X : (∀ i, I i) → K) (i : ι) {n : ℕ}
    (w : Fin n → I i → K) (h : ∀ j, w j ∈ rows X i) :
    (fun t : Fin n → I i => ∏ j, w j (t j)) ∈ rows (power X n) i := by
  let W := rows (power X n) i
  suffices ∀ (s : Finset (Fin n)) (u : Fin n → I i → K),
      (∀ j ∈ s, u j ∈ rows X i) → (∀ j ∉ s, u j ∈ Set.range (row X i)) →
      (fun t : Fin n → I i => ∏ j, u j (t j)) ∈ W from
    this Finset.univ w (fun j _ => h j) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u _ hu
    choose x hx using fun j => hu j (Finset.notMem_empty _)
    refine Submodule.subset_span ⟨fun k j => x j k,?_⟩
    funext t
    simp only [row,power]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hx j]
    unfold row
    congr 1
    funext k
    by_cases h : k = i
    · subst k; simp
    · simp [Function.update_of_ne h]
  | @insert j s hj ih =>
    intro u hu hsingle
    let F := fun (v : I i → K) (t : Fin n → I i) =>
      v (t j) * ∏ k ∈ Finset.univ.erase j, u k (t k)
    have he : (fun t : Fin n → I i => ∏ k, u k (t k)) = F (u j) :=
      funext fun t => (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    rw [he]
    suffices ∀ v ∈ Submodule.span K (Set.range (row X i)), F v ∈ W from
      this _ (hu j (Finset.mem_insert_self _ _))
    intro v hj'
    induction hj' using Submodule.span_induction with
    | mem v hv =>
      have hF : F v = fun t : Fin n → I i => ∏ k, Function.update u j v k (t k) := by
        funext t
        unfold F
        rw [← Finset.mul_prod_erase _ (fun k => Function.update u j v k (t k)) (Finset.mem_univ j),
          Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [hF]
      refine ih _ (fun k hk => ?_) (fun k hk => ?_)
      · rw [Function.update_of_ne (show k ≠ j by rintro rfl; contradiction)]
        exact hu _ (Finset.mem_insert_of_mem hk)
      by_cases h : k = j
      · subst k; simpa
      rw [Function.update_of_ne h]
      exact hsingle k (by simp [h,hk])
    | zero => simp only [F,Pi.zero_apply,zero_mul]; exact W.zero_mem
    | add a b _ _ ha hb =>
      have hF : F (a+b) = F a + F b := by ext; simp [F,add_mul]
      rw [hF]; exact W.add_mem ha hb
    | smul c a _ ha =>
      have hF : F (c • a) = c • F a := by ext; simp [F,mul_assoc]
      rw [hF]; exact W.smul_mem _ ha

theorem rows_asymptotic (X : (∀ i, I i) → K) (i : ι) :
    (Module.finrank K (rows X i) : ℝ) ≤ asymptoticRank X := by
  classical
  obtain ⟨r,f,_,hi,hs⟩ := pivot_map (rows X i)
  have hr : Module.finrank K (rows X i) ≤ r := by
    let L : rows X i →ₗ[K] (Fin r → K) := LinearMap.pi fun j =>
      (LinearMap.proj (f j)).comp (rows X i).subtype
    have hinj : Function.Injective L := hi
    simpa only [Module.finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hinj
  choose v hv using fun j : Fin r => hs (fun k => if k = j then 1 else 0)
  have he (j k : Fin r) : (v j).val (f k) = if k = j then 1 else 0 := congrFun (hv j) k
  have hp (n : ℕ) : r^n ≤ rank (power X n) := by
    let w := fun (b : Fin n → Fin r) (t : Fin n → I i) => ∏ j, (v (b j)).val (t j)
    have hw : ∀ b, w b ∈ rows (power X n) i :=
      fun b => power_rows X i (fun j => (v (b j)).val) (fun _ => Subtype.property _)
    have h := cardinal_of_samples (rows (power X n) i)
      (fun b j => f (b j)) w hw (fun a b => by simp [w,he,Finset.prod_boole,← funext_iff])
    simpa only [Fintype.card_fun,Fintype.card_fin] using h.trans (rows_rank (power X n) i)
  refine (Nat.cast_le.mpr hr).trans (le_ciInf fun n => ?_)
  have hm : (r : ℝ) ^ (n+1) ≤ rank (power X (n+1)) := by exact_mod_cast hp (n+1)
  have hh := Real.rpow_le_rpow (by positivity) hm
    (show 0 ≤ (((n+1 : ℕ) : ℝ))⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hh
  exact hh

end Tensor
end InvariantTensorRank
