/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapDifference
public import Mathlib.Combinatorics.Additive.RuzsaCovering

/-!
# A common code for all digits of a dilated difference
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

def alphabet (K b : ℕ) := (K^(2*b+1))^(b+1)

theorem cover_digit (ha : A.Nonempty) (hk : (A-A).card ≤ K*A.card)
    (hp : 0 < K) (ht : t ≤ b) :
    ∃ D : Finset ℂ, D.card ≤ K^(2*b+1) ∧ ∀ x ∈ A-A, ∃ v ∈ D, t • x-v ∈ A-A := by
  let F := (A-A).image (fun x => t • x)
  have hs : F+A ⊆ (t+1) • A - t • A := by
    intro z hz
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨a,h₁,c,h₂,rfl⟩ := mem_sub.mp hx
    rw [nsmul_sub,sub_add_eq_add_sub,add_nsmul,one_smul]
    exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,nsmul_mem_nsmul h₁,_,hw,rfl⟩,_,nsmul_mem_nsmul h₂,rfl⟩
  have hc : (F+A).card ≤ K^(2*b+1)*A.card :=
    ((card_le_card hs).trans (LineBound.iterated ha hk (t+1) t)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega)))
  obtain ⟨D,_,hd,hf⟩ := ruzsa_covering_add (A:=F) (K:=((K^(2*b+1) : ℕ) : ℝ)) ha
    (by exact_mod_cast hc)
  refine ⟨D,by exact_mod_cast hd,?_⟩
  intro x hx
  obtain ⟨v,hv,r,hr,he⟩ := mem_add.mp (hf (mem_image_of_mem _ hx))
  exact ⟨v,hv,by rw [←he,add_sub_cancel_left];exact hr⟩

/-- The call at digit b is used as the transition to the next level.
Recording the remaining digits costs a constant factor per level. -/
theorem common_digits (ha : A.Nonempty) (hk : (A-A).card ≤ K*A.card)
    (hp : 0 < K) (hn : (alphabet K b)^s < (A-A).card) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ j : ℕ, j < s → ∀ t : ℕ, t ≤ b →
      t • (b^j • d) ∈ (A-A)-(A-A) := by
  choose D hd hv using fun t : Fin (b+1) => cover_digit ha hk hp (Nat.le_of_lt_succ t.isLt)
  have h (t : Fin (b+1)) (x : ↥(A-A)) :
      ∃ v : ↥(D t), t.val • (x:ℂ) - (v:ℂ) ∈ A-A := by
    obtain ⟨v,hv',h'⟩ := hv t x x.property
    exact ⟨⟨v,hv'⟩,h'⟩
  choose f hf using h
  let top : Fin (b+1) := ⟨b,lt_add_one b⟩
  let step : ↥(A-A) → ↥(A-A) := fun x => ⟨b • (x:ℂ) - (f top x : ℂ),hf top x⟩
  let code : ↥(A-A) → Fin s → (t : Fin (b+1)) → ↥(D t) :=
    fun x j t => f t (step^[j.val] x)
  have hm : ¬Function.Injective code := by
    intro hi
    have he := Fintype.card_le_of_injective code hi
    have hc : Fintype.card ((t : Fin (b+1)) → ↥(D t)) ≤ alphabet K b := by
      rw [Fintype.card_pi]
      have hh := prod_le_prod (s := univ) (fun t _ => hd t)
      simpa [alphabet] using hh
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at he
    exact hn.not_ge (he.trans (Nat.pow_le_pow_left hc s))
  rw [Function.Injective] at hm
  push Not at hm
  obtain ⟨x,y,he,hx⟩ := hm
  have same (j : ℕ) (hj : j < s) (t : Fin (b+1)) :
      f t (step^[j] x) = f t (step^[j] y) := congrFun (congrFun he ⟨j,hj⟩) t
  let d := (x:ℂ) - (y:ℂ)
  have iterate (j : ℕ) (hj : j ≤ s) :
      (step^[j] x : ℂ) - (step^[j] y : ℂ) = b^j • d := by
    induction j with
    | zero => simp [d]
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ,mul_nsmul,
        ←ih (by omega),nsmul_sub]
      change b • (step^[j] x : ℂ) - (f top (step^[j] x) : ℂ) -
        (b • (step^[j] y : ℂ) - (f top (step^[j] y) : ℂ)) = _
      rw [same j (by omega),sub_sub_sub_cancel_right]
  refine ⟨d,fun h' => hx (Subtype.ext (sub_eq_zero.mp h')),?_⟩
  intro j hj t ht
  let i : Fin (b+1) := ⟨t,by omega⟩
  refine mem_sub.mpr ⟨_,hf i (step^[j] x),_,hf i (step^[j] y),?_⟩
  rw [same j hj,sub_sub_sub_cancel_right,← nsmul_sub,iterate j hj.le]

end Directions.BandGap.Lift.Rich
