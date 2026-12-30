module

public import Lift30.Background.Orders.Orbit
public import Lift30.Background.Orders.Shared

/-!
# Odd phases in a common regular polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim Directions.Torsion Chord

variable {P Q A B I U : Finset ℂ} {p q x y u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem odd_form {ι : Type*} {T : Finset ι} {x y : ι → ℂ} {F : Form}
    (hp : 0 < h) (ho : Odd h)
    (hi : Set.InjOn x ↑T) (hj : Set.InjOn y ↑T) (a : Arcs T x y h)
    (hf : F.Proper) (hm : F.Mixed) (he : ∀ i ∈ T, F.Holds (x i) (y i)) :
    T.card ≤ 4 := by
  obtain ⟨u,v,hu,hv,ha⟩ := a.scales
  obtain ⟨G,hG,h⟩ := Form.moves hi hj hf hm he hp (Nat.coprime_two_left.mpr ho) hu hv ha
  exact hG.square (u^2) (v^2) (pow_ne_zero _ hu)
    (pow_ne_zero _ hv) T (Subset.refl _) (fun i hi => by
      simpa only [mul_pow] using h i hi)

theorem Arc.odd_pencil (a : Arc A h) (b : Arc B h) (hh : Odd h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (A.filter fun x => partner p x ∈ B).card ≤ 4 := by
  let S := A.filter fun x => partner p x ∈ B
  let F : Form := ⟨conj p,-1,1,-p⟩
  have hf : F.Proper := by
    change conj p * -p ≠ -1*1
    rw [mul_neg,mul_one,Ne,neg_inj,mul_comm]
    exact Polar.off ho
  have hm : F.Mixed := ⟨Or.inr (neg_ne_zero.mpr hp),Or.inr one_ne_zero⟩
  have ar : Arcs S id (partner p) h := a.arcs b (fun _ hx => (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2)
  have holds (x) (hx : x ∈ S) : F.Holds x (partner p x) := by
    have he := through_partner (a.unit (mem_filter.mp hx).1) ho
    unfold Through at he
    simp only [Form.Holds,F]
    linear_combination he
  refine odd_form a.pos hh Function.injective_id.injOn ?_ ar hf hm holds
  intro x hx y hy e
  have he := holds y hy
  rw [←e] at he
  exact hf.inject (holds _ hx) he

theorem Arc.odd_old (a : Arc A h) (b : Arc B h) (hh : Odd h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (A.image (fan p) ∩ B).card ≤ 4 := by
  obtain ⟨u,hu,hA⟩ := a.phase
  obtain ⟨v,hv,hB⟩ := b.phase
  let w := -v/u
  have hw : ‖w‖ = 1 := by unfold w;rw [norm_div,norm_neg,hu,hv,div_one]
  have hsub : A.image (fan p) ∩ B ⊆
      (A.filter fun x => partner p x ∈ layer h w).image (fan p) := by
    intro d hd
    obtain ⟨hd,hm⟩ := mem_inter.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hx,?_⟩)
    rw [mem_layer a.pos (unit_ne hw)]
    unfold partner w
    rw [div_pow,div_pow,(mem_layer a.pos (unit_ne hu)).mp (hA hx),←neg_one_mul,
      ←neg_one_mul v,mul_pow,mul_pow,(mem_layer a.pos (unit_ne hv)).mp (hB hm)]
  exact ((card_le_card hsub).trans card_image_le).trans
    (a.odd_pencil ⟨a.pos,w,hw,Subset.refl _⟩ hh hp ho)


theorem Arc.odd_matches (a : Arc A h) (b : Arc B h) (hh : Odd h)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hq : q ≠ 0) (ho' : ‖q‖ ≠ 1) (hne : p^2 ≠ q^2) :
    (A.image (fan p) ∩ B.image (fan q)).card ≤ 12 := by
  obtain ⟨u,hu,ha⟩ := a.phase
  obtain ⟨v,hv,hb⟩ := b.phase
  obtain ⟨_,_,_,_,_,h₁,_⟩ := direction_orbit_finite a.pos hu hv ha hb hp ho hq ho' hne
  exact h₁ hh


theorem past_partner (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ‖p‖ ≠ 1)
    (hn : x ≠ y) (he : fan p x = fan p y) : partner p x = y := by
  have h := fan_chord (show p ≠ x from fun e => ho (e.symm ▸ hx))
    (show p ≠ y from fun e => ho (e.symm ▸ hy)) hn he
  rw [code_chord hy hx hn.symm] at h
  rw [partner,h,neg_neg,mul_div_cancel_right₀ _ (unit_ne hx)]

theorem Arc.half_loss (a : Arc A h) (ho : ‖p‖ ≠ 1) :
    2*A.card ≤ 2*(A.image (fan p)).card + (A.filter fun x => partner p x ∈ A).card := by
  let S := A.filter fun x => partner p x ∉ A
  let T := A.filter fun x => partner p x ∈ A
  have hs : S ⊆ A := filter_subset ..
  have ht : T ⊆ A := filter_subset ..
  have hc (x) (hx : x ∈ S) (y) (hy : y ∈ A) (e : fan p x = fan p y) : x = y := by
    by_contra hn
    exact (mem_filter.mp hx).2 (by rw [past_partner (a.unit (hs hx)) (a.unit hy) ho hn e];exact hy)
  have hi : Set.InjOn (fan p) ↑S := fun x hx y hy => hc _ hx _ (hs hy)
  have hd : Disjoint (S.image (fan p)) (T.image (fan p)) := by
    rw [disjoint_left]
    intro d hd he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨y,hy,e⟩ := mem_image.mp he
    obtain rfl := hc x hx y (ht hy) e.symm
    exact (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have h₂ : T.card ≤ 2*(T.image (fan p)).card := by
    apply card_le_mul_card_image
    intro d he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have hu : T.filter (fun y => fan p y = fan p x) ⊆ {x,partner p x} := by
      intro y hy
      rw [mem_insert,mem_singleton]
      by_cases e : x = y
      · exact Or.inl e.symm
      obtain ⟨hy,h⟩ := mem_filter.mp hy
      exact Or.inr (past_partner (a.unit (ht hx)) (a.unit (ht hy)) ho e h.symm).symm
    exact (card_le_card hu).trans (by have := card_insert_le x {partner p x};simp at this;exact this)
  have hu := card_le_card (union_subset (image_mono (fan p) hs) (image_mono (fan p) ht))
  rw [card_union_of_disjoint hd,card_image_of_injOn hi] at hu
  have hm : T.card+S.card=A.card := card_filter_add_card_filter_not ..
  change _ ≤ _ + T.card
  omega

theorem Arc.odd_loss (a : Arc A h) (hh : Odd h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    A.card ≤ (A.image (fan p)).card + 2 := by
  have := a.half_loss ho
  have := a.odd_pencil a hh hp ho
  omega

end Duo

end Directions
