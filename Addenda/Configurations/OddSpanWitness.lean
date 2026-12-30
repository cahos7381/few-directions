module

public import Addenda.Configurations.OddSpanBuild

/-!
# From an allowed rotation to an adjacent pair and the exact order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

variable (o : Piece w q e N)
include o

theorem Piece.center :
    Near (products (trim w q e)) (w^(2*e+3)*(w^2)^(q-1)) (w^(2*e+3)*(w^2)^q) := by
  have hq := o.start
  have hn := o.host
  have hw := o.unit
  have hd : Distinct w 3 := large_step o.step.1 (by omega)
  let x := w^(2*(q+e)+2)
  have hz : x≠0 := pow_ne_zero _ o.nz
  have hx : x∈products (trim w q e) := by
    rw [o.labels]
    exact mem_union_left _ (mem_tile.mpr ⟨q+e,by omega,by
      dsimp [x];rw [←pow_succ',←pow_mul,show 2*(q+e+1)=2*(q+e)+2 by omega]⟩)
  have h₁ : w^(2*e+3)*(w^2)^q=x*w := by
    dsimp [x]
    rw [←pow_mul,←pow_add,←pow_succ,show 2*e+3+2*q=2*(q+e)+2+1 by omega]
  have h₂ : w^(2*e+3)*(w^2)^(q-1)=x*conj w := by
    dsimp [x]
    rw [←pow_mul,←pow_add]
    simpa only [pow_one,show 2*(q+e)+2-1=2*e+3+2*(q-1) by omega] using
      (backward_pow hw (i:=1) (k:=2*(q+e)+2) (by omega))
  have hs : ∀ i≤q,w^(2*e+3)*(w^2)^i∈products (trim w q e) := by
    intro i hi
    rw [o.labels]
    exact mem_union_right _ (mem_tile.mpr ⟨i,by omega,rfl⟩)
  have ht : w≠conj w := by
    simpa only [pow_one] using hd.conj_ne hw (i:=1) (j:=1) (by omega) (by omega)
  obtain ⟨ha,hb⟩ := hd.range hw le_rfl
  have hv := (low_even hw ha hb (by omega : 2≤2*(q+e)) (by omega)).mpr o.step.2
  apply Near.reverse (prod_unit o.circle) (hs _ le_rfl) (hs _ (by omega))
  rw [h₁,h₂,symmetric_near (prod_unit o.circle) hx hw ht]
  intro z hZ h₃ h₄
  obtain ⟨r,hr,hl,rfl⟩ := o.bounds hZ
  obtain ⟨i,hi,hz'⟩ := strip_cover (r:=r) (k:=2*(q+e)+2) (l:=2*(q+e)) hw (by omega) (by omega)
  have he : i≠1 := by
    rintro rfl
    rw [pow_one] at hz'
    exact h₄ (hz'.resolve_left h₃)
  change w^r=x*w^i ∨ w^r=x*conj (w^i) at hz'
  rcases hz' with h'|h' <;> rw [h',mul_div_cancel_left₀ _ hz] <;>
    simpa only [conj_re] using hv i hi he

theorem Piece.cert : Certificate (trim w q e) 2 :=
  center_cert o.circle o.square (pow_ne_zero _ o.nz) (pow_ne_zero _ o.nz) (by omega)
    (by omega) (by have := o.start;omega) (by omega) (by omega) o.apart o.center

theorem Piece.order : ExactOrder (trim w q e) N := by
  have hq := o.start
  have hp := o.pos
  have he : FitsOrder (trim w q e) N := by
    refine ⟨AffineEquiv.refl _ _,?_⟩
    rw [show (trim w q e).image (AffineEquiv.refl ℝ ℂ)=trim w q e from image_id]
    intro z hz
    rcases mem_twinSet.mp hz with ⟨i,-,rfl⟩|⟨i,-,rfl⟩
    · rw [←pow_mul];exact power_root hp o.step.1.pow_eq_one _
    rw [←pow_mul,←pow_add];exact power_root hp o.step.1.pow_eq_one _
  refine ⟨hp,fun j hj => ⟨?_,he.more hp hj⟩⟩
  rintro ⟨F,hF⟩
  have hs : 1∈trim w q e := mem_twinSet.mpr (.inl ⟨0,by omega,pow_zero _⟩)
  have hg : w^2∈trim w q e := mem_twinSet.mpr (.inl ⟨1,by omega,pow_one _⟩)
  have hc : w^(2*e+3)∈trim w q e := mem_twinSet.mpr (.inr ⟨0,by omega,by rw [pow_zero,mul_one]⟩)
  have hu : 5≤(trim w q e).card := by rw [o.size];omega
  have h₁ := normalized_power hj hu o.circle hs hg hF
  have h₂ := normalized_power hj hu o.circle hs hc hF
  rw [show 2*e+3=2*(e+1)+1 by omega,pow_succ,pow_mul,mul_pow,←pow_mul,
    mul_comm (e+1),pow_mul,h₁,one_pow,one_mul] at h₂
  exact o.step.1.dvd_of_pow_eq_one j h₂

end Turn.Span

end Directions
