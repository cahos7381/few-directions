/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoScope

/-!
# The ratio and long-line alternatives trigger the two tests
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves

def charge (K C M : ℕ) := 2*(width C*M)+1+K

theorem charge_pos (K C M : ℕ) : 0 < charge K C M := by unfold charge;omega

theorem charge_bound (K C M : ℕ) (hk : 0 < k) :
    2*(width C*(M*k))+1+K ≤ charge K C M*k := by
  unfold charge
  rw [add_mul,add_mul,one_mul,mul_assoc,mul_assoc]
  have := Nat.le_mul_of_pos_right K hk
  omega

theorem targets_subset (h : Block P X Y E F K) (hs : G ⊆ F) :
    G.image Prod.fst ⊆ X := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact (mem_product.mp (h.edges (hs he))).1

def catches (P X : Finset ℂ) (B L c b W : ℕ) (e : ℂ × ℂ) :=
  ∃ A ∈ Icc 1 L, ∃ α ∈ ratioList W, inRatio P X B A c b α e

theorem Scope.ratio (h : Scope P G i r N L b)
    (hb : Block P X Y E F K) (hs : G ⊆ F)
    (ht : 0 < T) (ha : ∀ e ∈ G, Calm P K C T e)
    (hd : ∀ e ∈ G, ∀ f ∈ G, lane P T e=lane P T f)
    (he : e ∈ G) (hB : 0 < B) (hl : 2*N+L ≤ l)
    (hp : e ∉ packets P l l (B-1)) (hU : U ⊆ G.image Prod.fst)
    (hc : 6 ≤ U.card) (hu : Collinear ℝ (U : Set ℂ))
    (hx : e.1 ∈ U) (hw : w ∈ U) (hne : e.1 ≠ w)
    {α : ℝ} (hα : α ∈ ratioList W) (hz : e.1 + α • (w-e.1) ∈ X) :
    catches P X B (N+L) (charge K C T) b W e := by
  obtain ⟨hx',hy⟩ := mem_product.mp (hb.edges (hs he))
  have hw' := targets_subset hb hs (hU hw)
  obtain ⟨f,hf,hfw⟩ := mem_image.mp (hU hw)
  have hr := (ha _ hf).distance h.regular ht (ha _ he) (hd _ hf _ he)
    (i:=time P e) rfl (x:=w) (y:=e.1) (Or.inl hfw.symm) (Or.inl rfl)
  have h₁ := h.outer he (hU hw) hne
  have h₂ := h.horizon he hB hl hp hU hc hu hx hw hne
  have h₃ := hb.switched h.regular hx' hy hw' hne h₁.2
  let j := tick P w e.2
  have h₄ : 1 ≤ delta (time P e) j := by unfold delta j time;omega
  refine ⟨_,mem_Icc.mpr ⟨h₄,h.inner he (hU hw)⟩,α,hα,w,?_,hz⟩
  exact support_by h.regular hb (hs he) hw' hw' hne h₁.1.le h₂ (hb.cross hw' hy).bound
    h₃.symm (mul_one _).symm le_rfl le_rfl hr (mul_one _).ge

theorem row_full (hc : Rank.Projection.Clean P)
    (hu : U ⊆ X) (hx : X ⊆ P) (hk : 0 < k) (hn : k+1 ≤ U.card)
    (hl : Collinear ℝ (U : Set ℂ)) (he : x ∈ U) :
    ∃ w ∈ U, x ≠ w ∧ k ≤ (TwoObserver.row P X x w).card := by
  have hm : k ≤ (U.erase x).card := by have := card_erase_add_one he;omega
  obtain ⟨w,hw,hmax⟩ := exists_max_image (U.erase x) (horizontal x) (card_pos.mp (hk.trans_le hm))
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hw
  refine ⟨w,h₂,h₁.symm,hm.trans (card_le_card ?_)⟩
  intro u h
  obtain ⟨h₃,h₄⟩ := mem_erase.mp h
  exact mem_filter.mpr ⟨hu h₄,h₃.symm,through_tick hc (hu.trans hx) hl he h₂ h₁.symm he h₄ h₃.symm,
    hmax u h⟩

theorem Scope.line (h : Scope P G i r N L b)
    (hb : Block P X Y E F K) (hs : G ⊆ F)
    (hm : 0 < M*k) (ha : ∀ e ∈ G, Calm P K C (M*k) e)
    (he : e ∈ G) (hB : 0 < B) (hl : 2*N+L ≤ l)
    (hp : e ∉ packets P l l (B-1)) (hU : U ⊆ G.image Prod.fst)
    (hc : k+1 ≤ U.card) (hu : Collinear ℝ (U : Set ℂ))
    (hx : e.1 ∈ U) (hclose : ∀ w ∈ U, |place P i w-place P i e.1| ≤ (↑(R*k):ℤ))
    (hst : Stock P G R A M k e K) (hA : 0 < A*k) (hk : 6 ≤ k) (hk' : k^2 ≤ b) :
    onLine P X B A (charge K C M) k e := by
  obtain ⟨hx',hy⟩ := mem_product.mp (hb.edges (hs he))
  have ht := hU.trans (targets_subset hb hs)
  have hk₀ : 0 < k := by omega
  obtain ⟨w,hw,hne,hw'⟩ := row_full h.regular ht hb.left hk₀ hc hu hx
  refine ⟨w,?_,hw'⟩
  have h₁ := h.outer he (hU hw) hne
  have h₂ := h.horizon he hB hl hp hU (by omega) hu hx hw hne
  have h₃ := hb.switched h.regular hx' hy (ht hw) hne h₁.2
  have h₄ : delta (time P e) (tick P w e.2) ≤ A*k := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (hU hw)
    exact h.filled he hf (hclose _ hw) hA hst.inner
  have h₅ : ∃ up, Side up (time P e) (tick P w e.2) := by
    rcases h₃.lt_or_gt with h'|h'
    · exact ⟨false,h'⟩
    exact ⟨true,h'⟩
  obtain ⟨up,hup⟩ := h₅
  obtain ⟨f,hf,hd⟩ := hst.outer.far h.regular (fun _ hf => (ha _ hf).short) up
  obtain ⟨hf,hy',hlane,hup'⟩ := mem_filter.mp hf
  have hf' : f.1 ∈ X := (mem_product.mp (hb.edges (hs hf))).1
  obtain ⟨j,hj,hj',hd',h₆,h₇⟩ := intermediate (hb.cross hx' hy).bound
    (Angles.label_bound (ha _ hf).short.1) hup hup' h₄ hd
  have hr := (ha _ hf).distance h.regular hm (ha _ he) (lane_of hy' hlane)
    (i:=time P e) rfl (x:=f.1) (y:=e.1) (Or.inl rfl) (Or.inl rfl)
  have heq : time P f = tick P f.1 e.2 := by rw [time,hy']
  exact support_by h.regular hb (hs he) (ht hw) hf' hne (hk'.trans h₁.1.le) h₂ hj hj' hd'
    h₆ (by rw [←heq];exact h₇) hr (charge_bound _ _ _ hk₀)

end Directions.BandGap.Lift.TwoObserver
