/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoCell

/-!
# Clumping a long true line in the reference ranks
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Shelves

def Inverse (D q H I J W m T : ℕ) : Prop :=
  ∀ {P U X Y : Finset ℂ} {E : Finset (ℂ × ℂ)} {i : ℕ} {r : ℤ},
    Rank.Projection.Clean P → Within P U i r (D*T) → U.card ≤ D*T →
    X ⊆ U → Y ⊆ U → E ⊆ Y ×ˢ X → T^2 ≤ q*E.card → Disjoint E (lit P J m) →
    Dictionary E H T → LineBound X (T/(2*I)) → SixRatio X W

theorem inverses (D q H : ℕ) (hd : 0 < D) :
    ∃ I J W, 0 < I ∧ 0 < J ∧ ∀ m, ∀ᶠ T in atTop, Inverse D q H I J W m T :=
  local_inverse D q H hd

theorem Scope.domain (h : Scope P G i r (W*T) L b) (ht : 0 < T) :
    ∃ U, Within P U i (r-↑(W*T)) ((2*W+1)*T) ∧ U.card ≤ (2*W+1)*T ∧
      G.image Prod.fst ⊆ U ∧ G.image Prod.snd ⊆ U := by
  let U := P.filter fun p => place P i p-r ∈ Tail.axis (W*T)
  refine ⟨U,⟨filter_subset _ _,?_⟩,?_,?_,?_⟩
  · intro x hx
    have hh := mem_Icc.mp (mem_filter.mp hx).2
    rw [add_mul,one_mul,mul_assoc]
    omega
  · have hh : U.card ≤ 2*(W*T)+1 := rank_ball (N:=W*T) (t:=i) (r:=r)
      h.regular (filter_subset _ _) (fun _ hu => abs_le.mpr (mem_Icc.mp (mem_filter.mp hu).2))
    rw [add_mul,one_mul,mul_assoc]
    omega
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨(mem_offDiag.mp (h.near e he).edge).1,(h.near e he).left⟩
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨(mem_offDiag.mp (h.near e he).edge).2.1,(h.near e he).right⟩

theorem columns_bound (hd : 0 < D) (hi : 0 < I)
    (hr : 4*I*D ≤ R) (hk : 4*I*k ≤ T) :
    k*(D*T/(R*k)+1) ≤ T/(2*I) := by
  have h₁ : 4*I*(k*(D*T/(R*k))) ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = 4*I*D*(D*T/(R*k)*k) := by ring
      _ ≤ R*(D*T/(R*k)*k) := Nat.mul_le_mul_right _ hr
      _ = (D*T/(R*k))*(R*k) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le (show 0 < 2*I by positivity)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact le_trans (le_of_eq (show 2*(k*(D*T/(R*k)+1)*(2*I)) =
    4*I*(k*(D*T/(R*k)))+4*I*k by ring)) ((Nat.add_le_add h₁ hk).trans_eq (two_mul _).symm)

theorem clump (hd : 0 < D) (hi : 0 < I) (hk : 0 < k)
    (hr : 4*I*D ≤ R) (ht : 4*I*k ≤ T)
    (hw : Within P U i r (D*T)) (hs : X ⊆ U) (hl : ¬LineBound X (T/(2*I))) :
    ∃ V ⊆ X, k+1 ≤ V.card ∧ Collinear ℝ (V : Set ℂ) ∧
      ∀ x ∈ V, ∀ y ∈ V, |place P i x-place P i y| ≤ (↑(R*k):ℤ) := by
  unfold LineBound at hl
  push Not at hl
  obtain ⟨V,hv,hv',hn⟩ := hl
  let p (x : ℂ) := (place P i x-r).toNat
  let f (x : ℂ) := p x/(R*k)
  let Z := Finset.range (D*T/(R*k)+1)
  have hm (x) (hx : x ∈ V) : f x ∈ Z := by
    obtain ⟨h₁,h₂⟩ := hw.2 x (hs (hv hx))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by unfold p;omega)))
  have h₀ : ∃ z ∈ Z, k < (V.filter fun x => f x=z).card := by
    by_contra! h
    have h' : V.card ≤ k*Z.card := card_le_mul_card_image_of_maps_to (f:=f) hm k h
    rw [show Z.card=D*T/(R*k)+1 from card_range _] at h'
    exact hn.not_ge (h'.trans (columns_bound hd hi hr ht))
  obtain ⟨z,_,hz⟩ := h₀
  have hR := (show 0 < 4*I*D by positivity).trans_le hr
  refine ⟨_,(filter_subset _ V).trans hv,hz,hv'.subset (coe_subset.mpr (filter_subset _ V)),?_⟩
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have h₁ := (hw.2 x (hs (hv hx))).1
  have h₂ := (hw.2 y (hs (hv hy))).1
  have h₃ := same_block (Nat.mul_pos hR hk) (i:=p x) (j:=p y) (hx'.trans hy'.symm)
  unfold p delta at h₃
  exact abs_le.mpr ⟨by omega,by omega⟩

end Directions.BandGap.Lift.TwoObserver
