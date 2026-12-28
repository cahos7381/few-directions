module

public import Directions.NearMinimum.LowRowsEnlarge

/-!
# Two translates of the same three-element set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

def spin (z : ℂ) (S : Finset ℂ) := S.image (z * ·)

theorem spin_count (hz : z≠0) (S : Finset ℂ) : (spin z S).card=S.card :=
  card_image_of_injective _ (mul_right_injective₀ hz)

theorem spin_tile (z u v : ℂ) : spin z (tile u v)=(shapeRow u v z).pts := by
  simp [spin,tile,shapeRow,Tri.pts,mul_comm]

theorem spin_twice (x y : ℂ) (S : Finset ℂ) : spin (x*y) S=spin x (spin y S) := by
  simp [spin,image_image,mul_assoc,Function.comp_def]

theorem spin_ok (hh : 0<h) (hz : z∈poly h) (hs : S⊆poly h) : spin z S⊆poly h := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact mul_mem_roots hh hz (hs hx)

theorem paired (hh : 0<h) (hz : z∈poly h) (hs : S⊆poly h) (hv : S=tile u v)
    (ht : S.card=3) (hd : Disjoint S (spin z S)) (hb : B⊆S)
    (he : ∀ b∈B, spin b S=S)
    (hm : 0<m) (hdv : m∣h) (hz' : z∈poly m) (hb' : B⊆poly m)
    (hn : 6≤n) (hl : n≤m+6) (hk : m+3≤k) :
    2*B.card∈feasibleRows n k := by
  have hz₀ := unit_ne (roots_unit hh hz)
  have hp : u≠1 ∧ v≠1 ∧ u≠v := by
    rw [hv,tile] at ht
    grind
  let X := S ∪ spin z S
  let A := B ∪ spin z B
  have hab : spin z B⊆spin z S := image_mono _ hb
  have hx : X⊆poly h := union_subset hs (spin_ok hh hz hs)
  have ha : A⊆X := union_subset_union hb hab
  have hl' (a) (hm : a∈A) : (shapeRow u v a).pts ⊆ X := by
    rw [←spin_tile,←hv]
    rcases mem_union.mp hm with hm|hm
    · rw [he _ hm]
      exact subset_union_left
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    rw [spin_twice,he _ hb]
    exact subset_union_right
  have ht' (a) (hm : a∈A) : (shapeRow u v a).Proper X := by
    have hu : u∈S := by simp [hv,tile]
    have hw : v∈S := by simp [hv,tile]
    have hq := legal hh (hs hu) (hs hw) (hx (ha hm)) hp.1 hp.2.1 hp.2.2
    exact ⟨hl' _ hm (by simp [Tri.pts]),hl' _ hm (by simp [Tri.pts]),
      hl' _ hm (by simp [Tri.pts]),hq.2.2.2⟩
  refine complete_six hh hx ht' ?_ ?_ (W:=spin z S) ?_ ((spin_count hz₀ _).trans ht)
    hm hdv (union_subset hb' (spin_ok hm hz' hb')) hn hl hk
  · rw [show X=S∪spin z S from rfl,card_union_of_disjoint hd,spin_count hz₀,ht]
  · rw [show A=B∪spin z B from rfl,card_union_of_disjoint (hd.mono hb hab),spin_count hz₀,two_mul]
  intro a hm p hp' hne
  rw [←spin_tile,←hv] at hne
  rcases mem_union.mp hm with hm|hm
  · rw [he _ hm] at hne
    have ht := mem_image_of_mem (a * ·) ((mem_union.mp hp').resolve_left hne)
    change a*p∈spin a (spin z S) at ht
    rwa [←spin_twice,mul_comm,spin_twice,he _ hm] at ht
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
  rw [spin_twice,he _ hb] at hne
  have ht := mem_image_of_mem (z*b * ·) ((mem_union.mp hp').resolve_right hne)
  change z*b*p∈spin (z*b) S at ht
  rwa [spin_twice,he _ hb] at ht

end Library

end CompleteViews

end Directions
