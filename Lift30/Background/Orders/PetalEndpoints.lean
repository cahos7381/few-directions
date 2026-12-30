module

public import Lift30.Background.Orders.PetalPrune

/-!
# A subset of the consecutive layers always has a free endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


theorem interrupted (hs : S⊆layers g h k) (hn : S.Nonempty) (hh : 0<h)
    (hg : g≠0) (hd : Distinct (g^h) (2*k)) :
    ∃ u∈S, g*u∉S := by
  let C := (range k).filter fun i => ∃ v∈roots h, g^i*v∈S
  have hc : C.Nonempty := by
    obtain ⟨z,hz⟩ := hn
    obtain ⟨i,hi,u,hu,rfl⟩ := mem_layers.mp (hs hz)
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,u,hu,hz⟩⟩
  obtain ⟨i,hi,hmax⟩ := C.exists_max_image id hc
  obtain ⟨hi,v,hv,he⟩ := mem_filter.mp hi
  have hl := mem_range.mp hi
  refine ⟨_,he,fun ht => ?_⟩
  rw [←mul_assoc,←pow_succ'] at ht
  obtain ⟨j,hj,y,hy,heq⟩ := mem_layers.mp (hs ht)
  have hu := (coord_inj hg hd hh (by omega : j<2*k)
    (by omega : i+1<2*k) hy hv heq).1
  have hw : j ≤ i := hmax _ (mem_filter.mpr ⟨mem_range.mpr hj,_,hy,heq.symm ▸ ht⟩)
  omega

theorem free (hs : S⊆layers g h k) (hn : S.Nonempty) (hh : 0<h)
    (hg : g≠0) (hd : Distinct (g^h) (2*k)) (q : ℂ) :
    ∃ u, u∈loose S q ∨ u∈loose S (g*q) := by
  obtain ⟨x,hx,he⟩ := interrupted hs hn hh hg hd
  by_cases hp : ∃ y∈S, x≠y ∧ x*y=q
  · obtain ⟨y,hy,-,rfl⟩ := hp
    refine ⟨y,.inr (mem_filter.mpr ⟨hy,?_⟩)⟩
    rintro ⟨z,hz,-,hw⟩
    have hy₀ : y≠0 := by
      obtain ⟨i,-,v,hv,rfl⟩ := mem_layers.mp (hs hy)
      exact mul_ne_zero (pow_ne_zero _ hg) (unit_ne (roots_unit hh hv))
    have ha : z=g*x := mul_right_cancel₀ hy₀ (by rw [mul_comm z,hw,mul_assoc])
    exact he (ha ▸ hz)
  exact ⟨_,.inl (mem_filter.mpr ⟨hx,hp⟩)⟩

theorem attain (hc : Counts n m h k r) (hl : m+5≤2*n) (hg : ‖g‖=1)
    (hd : Distinct (g^h) (2*k)) (hp : IsPrimitiveRoot p h) (hj : n≤k*(2*j)) :
    ∃ S : Finset ℂ, S.card=n ∧ Sample S g h k r ∧ missed S (g^(k-2)*p) (g^(k-1)*p)≤2*j := by
  have hk := hc.2.1
  have hw := hc.2.2.1
  obtain ⟨R,hs,ht,hn,hb⟩ := columns hc.1 hp (by omega : n≤k*h) hj
  have he : g*(g^(k-2)*p)=g^(k-1)*p := by rw [←mul_assoc,←pow_succ',show k-2+1=k-1 by omega]
  have hu := pair_price hc.1 (unit_ne hg) hd hs ht hk
  rw [←strip_card hc.1 (unit_ne hg) hd hs] at hn
  have hh : UnitSet (strip g k R) := fun _ hx => layers_unit hc.1 hg _ (strip_sub hs hx)
  obtain ⟨S,hS,hc',hv⟩ := trim hh (fun _ hy hne =>
    free (hy.trans (strip_sub hs)) hne hc.1 (unit_ne hg) hd (g^(k-2)*p)) hn
  rw [he] at hv
  exact ⟨S,hc',⟨hg,hd,hk,hc.thick hl,hS.trans (strip_sub hs),by omega⟩,
    hv.trans (hu.trans hb)⟩

end Turn.Petals

end Directions
