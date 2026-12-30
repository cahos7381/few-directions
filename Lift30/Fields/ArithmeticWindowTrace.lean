/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowSums

/-!
# The trace test for an arbitrary dense signed geometric progression
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


open Hyper

theorem point_inj (ha : α≠0) (hb : β≠0) (hf : β^2≠1) :
    Function.Injective (point α β) := by
  intro i j e
  have hv := congrArg Complex.re e
  rw [point_re,point_re] at hv
  have ht := mul_left_cancel₀ ha hv
  apply pow_right_injective₀ (sq_pos_of_ne_zero hb) hf
  dsimp only
  rw [←pow_mul,←pow_mul,mul_comm 2 i,mul_comm 2 j,pow_mul,pow_mul,ht]

namespace PairRun
variable (o : PairRun P α β h k)
include o

omit o in
theorem signed_over (ha₀ : α≠0) (hb₀ : β≠0) (hf₀ : β^2≠1)
    (hm : ∀ x∈P, ∃ i, x=point α β i ∨ x= -point α β i)
    (ht : β+β⁻¹∈K) : Over K P := by
  obtain ⟨F,hF,h₀,h₁⟩ := Three.Hyperbolic.chart_exists ha₀ hb₀ hf₀
  have hf : ∀ x, F.linear x=F x := fun x => by rw [affine_linear F x,hF,add_zero]
  have ha : ∀ i, PointOver K (F.linear (point α β i)) := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero => rw [hf,h₀];simp [PointOver]
    | one => rw [hf,h₁];simp [PointOver]
    | more i ih ih' =>
      rw [Three.Hyperbolic.recurrence ha₀ hb₀,map_sub,map_smul]
      exact point_sub (point_smul ht ih') ih
  have hb : ∀ z∈P.image F, PointOver K z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [←hf]
    obtain ⟨i,rfl|rfl⟩ := hm _ hx
    · exact ha i
    rw [map_neg]
    simpa using (show PointOver K ((-1:ℝ) • F.linear (point α β i))
      from point_smul (by simp) (ha i))
  have := over_image (of_coordinates hb) F.symm
  rwa [image_affine_symm] at this

theorem over (ht : β+β⁻¹∈K) : Over K P := by
  refine signed_over o.scale o.step o.free ?_ ht
  intro x hx
  obtain ⟨i,_,he⟩ := o.mem _ hx
  exact ⟨i,he.imp_right And.right⟩

theorem trace (ho : Over K P) (hm : 2*(codes P).card+20≤5*P.card) :
    β+β⁻¹∈K := by
  obtain ⟨γ,ha,hs⟩ := o.dense hm
  let F := AffineEquiv.refl ℝ ℂ
  let c := γ^2*β^k
  have hf : P.image F=P := by simp [F]
  have hx : ∀ i : ℕ, i≤3 → -wrap (c*β^i)∈codes (P.image F) := by
    intro i hi
    have ht : ∀ x∈occupied P γ β k,x≤k+i := by
      intro x hx
      have h := mem_range.mp (mem_filter.mp hx).1
      omega
    obtain ⟨u,hu,v,hv,huv,he⟩ := central ht (by omega)
    have hn := (point_inj ha o.step o.free).ne huv
    have hy := code_sub_mem (mem_filter.mp hu).2 (mem_filter.mp hv).2 hn
    rw [chord_code (hyp_point ha o.step _) (hyp_point ha o.step _) hn,point_re,point_re,
      show γ*β^u*(γ*β^v)=c*β^i by unfold c;rw [mul_assoc (γ^2),←pow_add,←he,pow_add];ring] at hy
    rwa [hf]
  obtain ⟨t,ht,he⟩ := ho.cross F (hx 0 (by omega)) (hx 1 (by omega))
    (hx 2 (by omega)) (hx 3 (by omega))
  rw [projected_ratio] at he
  have hc : c≠0 := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero k o.step)
  have hβ : β≠1 := fun h => o.free (by rw [h,one_pow])
  have hm := ratio_progression (Complex.ofReal_ne_zero.mpr hc) (Complex.ofReal_ne_zero.mpr o.step)
    (show (β:ℂ)≠1 by exact_mod_cast hβ)
  push_cast at he
  rw [pow_zero,mul_one,pow_one,mul_comm (c:ℂ) _,mul_comm (c:ℂ) _,mul_comm (c:ℂ) _,hm] at he
  have h : t=2+(β+β⁻¹) := by exact_mod_cast he
  rw [show β+β⁻¹=t-2 by linarith]
  exact K.sub_mem ht (by norm_num)


end PairRun

end Directions.BandGap.Lift.Drop.Gram.Window
