module

public import Directions.Arithmetic.CoronaAvoid

/-!
# Least orders and a sharp lower bound with a missing label
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


theorem plain_fit (hs : S⊆roots h) : FitsOrder S h :=
  ⟨AffineEquiv.refl ℝ ℂ,by simpa using hs⟩

theorem over_half (hn : 5≤P.card) (hh : 0<h) (hs : h<2*P.card) (hf : FitsOrder P h) :
    ExactOrder P h := by
  obtain ⟨j,hj⟩ := hf.least hh hn
  have he : j=h := by
    obtain ⟨r,hr⟩ := (hj.2 h hh).mp hf
    have hb := hj.fits.size hj.1
    have hc : r<2 := by
      by_contra! hl
      have ha := Nat.mul_le_mul_left j hl
      omega
    interval_cases r <;> simp_all
  exact he ▸ hj

theorem unit_products (hu : UnitSet (coords A)) :
    products (coords A)=coords (restricted A) := by
  ext z
  rw [mem_products hu]
  constructor
  · rintro ⟨x,hx,y,hy,hn,rfl⟩
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_coords.mpr (mul_mem_restricted hu' hv (ne_of_apply_ne Units.val hn))
  intro hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨u,hu',v,hv,hn,rfl⟩ := mem_restricted.mp hw
  exact ⟨_,mem_coords.mpr hu',_,mem_coords.mpr hv,fun he => hn (Units.ext he),rfl⟩

theorem lower_products (hu : UnitSet S) (h₁ : 1∈S) (hm : 1∉products S) :
    2*S.card≤(products S).card+4 := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  rw [unit_products hu] at hm ⊢
  rw [card_coords,card_coords]
  have hx : (1:ℂˣ)∈A := mem_coords.mp h₁
  have hy : (1:ℂˣ)∈missing A := mem_sdiff.mpr
    ⟨by simpa using mul_mem_mul hx hx,fun ht => hm (mem_coords.mpr ht)⟩
  exact (CompleteViews.Rates.circle_missing hu ⟨_,hy⟩).1

theorem cut_exists (hh : 0<h) (he : Even h) (ho : ∃ r, 1<r ∧ Odd r ∧ r∣h) :
    ∃ S δ, Cut S h δ := by
  obtain ⟨r,hr,ho,hd⟩ := ho
  have hx := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) hd
  obtain ⟨j,hj⟩ := ho
  exact ⟨_,_,make_cut hh hx (isPrimitiveRoot_exp (2*r) (by omega)) hr (k:=j+1) (by omega)⟩

end Turn.Critical

end Directions
