module

public import Lift30.Background.Orders.PetalAlign

/-!
# The optimal endpoint budget for every admissible order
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


theorem place_pair (f : Scale N Q F a b) (hs : S⊆roots N)
    (hp : p∈products S) (ht : p*jump F a b∈products S) :
    ∃ (P : Finset ℂ) (L : PlaneMap), P.image L=S ∧ Set.InjOn Complex.re ↑P ∧
      vacancies P 0=missed S p (p*jump F a b) := by
  have hu : UnitSet S := fun _ hx => roots_unit f.pos (hs hx)
  have hp' : p∈roots N := by
    obtain ⟨x,hx,y,hy,-,rfl⟩ := (mem_products hu).mp hp
    exact mul_mem_roots f.pos (hs hx) (hs hy)
  let : NeZero N := ⟨f.pos.ne'⟩
  obtain ⟨j,-,rfl⟩ := f.primitive.eq_pow_of_pow_eq_one ((mem_roots f.pos).mp hp')
  obtain ⟨w,L,hw⟩ := f.align j
  have he := change_affine S L
  rw [←pow_succ] at ht ⊢
  exact ⟨_,_,he,(hw.regular (he.subset.trans hs)).sep,align_pair hw he hs hp ht⟩

theorem Counts.tight (hc : Counts n m h k r) (hn : 5≤n)
    (hl : m+5≤2*n) (ha : m<N) (hs : h∣N) (hj : n≤k*(2*j)) :
    ∃ P : Finset ℂ, P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P 0≤2*j ∧ ExactOrder P N := by
  have hk := hc.2.1
  have hp := hc.1
  have hh := hc.n_le
  obtain ⟨Q,F,a,b,f⟩ := obtain_scale (by omega : 5≤N)
  let g := jump F a b
  let w := cexp (2*Real.pi*Complex.I/h)
  have hw : IsPrimitiveRoot w h := isPrimitiveRoot_exp _ hp.ne'
  have hg : ‖g‖=1 := roots_unit f.pos ((mem_roots f.pos).mpr f.primitive.pow_eq_one)
  obtain ⟨S,hS,e,hu⟩ := attain hc hl hg (order_step hc ha hs f.primitive) hw hj
  have hs' := e.inside.trans (layers_sub hp f.pos hs f.primitive.pow_eq_one)
  have hv : g^(k-2)*w*jump F a b=g^(k-1)*w := by
    rw [mul_right_comm,←show g=jump F a b from rfl,←pow_succ,show k-2+1=k-1 by omega]
  have ht (i) (hi : i<2*k-1) : g^i*w∈products S := by
    rw [e.labels]
    exact mem_layers.mpr ⟨_,hi,_,(mem_roots hp).mpr hw.pow_eq_one,rfl⟩
  obtain ⟨P,L,he,hx,hb⟩ := place_pair f hs' (ht (k-2) (by omega)) (by rw [hv];exact ht _ (by omega))
  rw [hv] at hb
  have hc' : P.card=n := by rw [←card_image_of_injective P L.injective,he,hS]
  have hN := e.exact he (by omega) f.pos hs f.primitive
  exact ⟨P,hc',hN.fits.ellipse f.pos,hx,by
    rw [card_lines,←card_codes_affine L,he,e.count,hc.2.2.2.1],hb.trans_le hu,hN⟩

end Turn.Petals

end Directions
