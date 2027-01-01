/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoTrigger

/-!
# A dense cell with all its nested auxiliary rows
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
variable {a₀ : ℕ × ℕ}

def cell (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (T : ℕ) (a : ℕ × ℕ) :=
  E.filter fun e => lane P T e = a

theorem cell_subset (h : F ⊆ E) : cell P F T a₀ ⊆ cell P E T a₀ :=
  filter_subset_filter _ h

theorem cell_equal (he : e ∈ cell P E T a₀) (hf : f ∈ cell P E T a₀) :
    lane P T e = lane P T f := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm

theorem Dense.cell (h : Dense P d E) (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Angles.Short P K e)
    (hn : (lines P).card ≤ D*P.card) (hs : T ≤ P.card) (ht : 0 < T) :
    ∃ a, T^2 ≤ 2*(D+1)*d*(TwoObserver.cell P E T a).card := by
  let A := bins (lines P).card T ×ˢ bins P.card T
  have ha : A.Nonempty := ⟨(0,0),mem_product.mpr
    ⟨mem_range.mpr (Nat.succ_pos _),mem_range.mpr (Nat.succ_pos _)⟩⟩
  obtain ⟨a,_,hx⟩ := exists_max_image A (fun a => (TwoObserver.cell P E T a).card) ha
  let G := TwoObserver.cell P E T a
  have hG : E.card ≤ G.card*A.card := by
    apply card_le_mul_card_image_of_maps_to (f:=lane P T)
    · exact fun e h => key_mem hc (he e h).swap _
    exact hx
  have hA : A.card*T^2 ≤ 2*(D+1)*P.card^2 := by
    have h₁ := bins_size hn hs
    have h₂ := bins_size (show P.card ≤ 1*P.card by simp) hs
    unfold A
    rw [card_product]
    exact le_trans (le_of_eq (show
      (bins (lines P).card T).card * (bins P.card T).card * T^2 =
      ((bins (lines P).card T).card * T) * ((bins P.card T).card * T) by ring))
      ((Nat.mul_le_mul h₁ h₂).trans_eq (by ring))
  refine ⟨a,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (ht.trans_le hs) 2)
  calc
    _ ≤ d*(G.card*A.card)*T^2 := Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ hG))
    _ = d*G.card*(A.card*T^2) := by ring
    _ ≤ d*G.card*(2*(D+1)*P.card^2) := Nat.mul_le_mul_left _ hA
    _ = P.card^2*(2*(D+1)*d*G.card) := by ring

theorem Plentiful.cell (hs : S ∣ T) (he : e ∈ TwoObserver.cell P E T a₀)
    (hp : Plentiful P E S m e) :
    Plentiful P (TwoObserver.cell P E T a₀) S m e := by
  intro up
  apply (hp up).trans_le
  apply card_le_card
  intro f hf
  obtain ⟨hf,hy,ht,hu⟩ := mem_filter.mp hf
  have hl := (lane_of hy (nested_block hs ht)).trans (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hl⟩,hy,ht,hu⟩

theorem Stock.cell (ha : A ∣ M) (hm : M*k ∣ T) (he : e ∈ TwoObserver.cell P E T a₀)
    (hp : Stock P E R A M k e K) :
    Stock P (TwoObserver.cell P E T a₀) R A M k e K :=
  ⟨hp.inner.cell ((Nat.mul_dvd_mul_right ha k).trans hm) he,hp.outer.cell hm he⟩

theorem cell_scope (hc : Rank.Projection.Clean P) (hb : Block P X Y E F K) (hs : G ⊆ F)
    (ha : ∀ e ∈ G, Calm P K C T e) (ht : 0 < T)
    (he : e ∈ cell P G T a₀)
    (hv : View P (width C*T) q H L b e) :
    ∃ r, Scope P (cell P G T a₀) (time P e) r (width C*T) L b ∧
      Recorded P (time P e) r (width C*T) q H := by
  obtain ⟨r,hr,hp,hw⟩ := hv
  have h₁ : cell P G T a₀ ⊆ F := (filter_subset _ _).trans hs
  refine ⟨r,⟨hc,?_,?_,?_,hp⟩,hw⟩
  · intro f hf
    exact (ha f (mem_filter.mp hf).1).nearby hc ht (ha e (mem_filter.mp he).1)
      (cell_equal hf he) hr
  · exact fun _ hf _ hg => hb.aligned (h₁ hf) (h₁ hg)
  exact fun _ hf _ hg => hb.ne (mem_product.mp (hb.edges (h₁ hf))).1
    (mem_product.mp (hb.edges (h₁ hg))).2

theorem Scope.screen (h : Scope P G i r (W*T) L b)
    (hw : Recorded P i r (W*T) (2*q*W^2) H)
    (hs : Z ⊆ G) (hn : T^2 ≤ q*Z.card) :
    ∃ V ⊆ Z, T^2 ≤ 2*q*V.card ∧ Dictionary (V.image Prod.swap) (H*W) T := by
  let U := Z.image Prod.swap
  have hu : ∀ f ∈ U, Nearby P i r (W*T) f := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    exact (h.near _ (hs he)).swap
  obtain ⟨V,hV,hc,hv⟩ := hw U hu
  let F := V.image Prod.swap
  have hf : F ⊆ Z := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨g,hg,rfl⟩ := mem_image.mp (hV hf)
    exact hg
  have heq : F.image Prod.swap = V := by
    unfold F
    rw [image_image]
    simp
  refine ⟨F,hf,?_,?_⟩
  · have h₁ : U.card=Z.card := card_image_of_injective _ Prod.swap_injective
    have h₂ : F.card=V.card := card_image_of_injective _ Prod.swap_injective
    rw [h₁,←h₂,mul_pow,mul_comm _ (W^2),mul_assoc] at hc
    have h₃ := Nat.lt_of_mul_lt_mul_left hc
    rw [mul_assoc,Nat.mul_sub] at h₃
    rw [mul_assoc]
    omega
  rw [heq]
  obtain ⟨f,g,hf,hg⟩ := hv
  exact ⟨f,g,hf,hg.trans_eq (mul_assoc ..).symm⟩

end Directions.BandGap.Lift.TwoObserver
