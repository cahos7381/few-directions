module

public import Directions.Occupancy.QuarterArc

/-!
# Reflection of the full regular polygon

Only the ambient polygon is reflected. When both exceptions are present
a single deleted vertex cannot affect both opposite open arcs together
with their contacts.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

variable {P : Finset ℂ} {p t u z x y : ℂ} {n : ℕ}

theorem Touch.axis_eq (ht : Touch p t) (hu : Touch p u) (hn : t ≠ u) :
    t*u*conj p = p := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  linear_combination p * (ht.polar hu hn) - conj p * (ht.centre_eq hu hn)

theorem axis_fan (hx : ‖x‖ = 1) (hp : ‖p‖ ≠ 1) (he : x^2*conj p = p) :
    fan p x = x^2 := by
  have hne : x ≠ p := fun e => hp (e ▸ hx)
  rw [fan,code,div_eq_iff (show conj (x-p) ≠ 0 by simpa only [map_ne_zero] using sub_ne_zero.mpr hne),map_sub]
  linear_combination he - x * unit_conj hx

theorem axis_forbidden (hg : General P) (hm : p ∈ P) (hp : ‖p‖ ≠ 1)
    (hx : x ∈ P) (hu : ‖x‖ = 1) (ha : -x ∈ P ∨ -p ∈ P)
    (hp0 : p ≠ 0) (he : x^2*conj p = p) : False := by
  have hf : fan p (-x) = fan p x := by
    rw [axis_fan hu hp he,axis_fan (by rwa [norm_neg]) hp (by rwa [neg_sq]),neg_sq]
  rcases ha with hn|hn
  · have h₁ : p ≠ -x := fun e => hp (by rw [e,norm_neg,hu])
    have h₂ : p ≠ x := fun e => hp (by rw [e,hu])
    exact hg _ hm _ hn _ hx h₁ h₂ (fun e => unit_ne hu (neg_eq_self.mp e))
      ((collinear_iff_code h₁ h₂).mpr hf)
  exact Filling.axis_excluded hg hm hn hp0 hp hx hu hf

theorem other_side (hn : 0 < n) (he : Even n) (hm : (roots n \ P).card ≤ 1)
    (ha : roots n ⊆ P ∨ -p ∈ P) :
    (∀ x ∈ roots n, 1 ≤ (x*conj p).re → x ∈ P) ∨
    (-p ∈ P ∧ ∀ x ∈ roots n, 1 ≤ (x*conj p).re → -x ∈ P) := by
  by_cases h : ∀ x ∈ roots n, 1 ≤ (x*conj p).re → x ∈ P
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx,h₁,hx'⟩ := h
  refine Or.inr ⟨ha.resolve_left (fun hh => hx' (hh hx)),?_⟩
  intro y hy h₂
  by_contra hne
  have hy' : -y ∈ roots n := by rwa [mem_roots hn,he.neg_pow,← mem_roots hn]
  have eq := card_le_one.mp hm _ (mem_sdiff.mpr ⟨hx,hx'⟩) _ (mem_sdiff.mpr ⟨hy',hne⟩)
  rw [eq,neg_mul,neg_re] at h₁
  linarith

theorem no_pair (hi : SingleInterior P z) (hp : p ∈ P) (ho : ‖p‖ ≠ 1)
    (ht : Touch p t) (hu : Touch p u) (hne : t ≠ u)
    (ht₁ : ‖t‖ = 1) (hu₁ : ‖u‖ = 1) (ht₂ : t ∈ P) (hu₂ : u ∈ P)
    (hx : x ∈ P) (hy : y ∈ P) (hx₁ : ‖x‖ = 1) (hy₁ : ‖y‖ = 1)
    (h₁ : 1 < (x*conj p).re) (h₂ : 1 < (y*conj p).re) (hxy : x ≠ y) : False := by
  have a : x = z := by
    by_contra he
    exact behind ht hu hne ht₁ hu₁ hx₁ ho h₁ hp ht₂ hu₂ (hi.vertex hx he)
  have b : y = z := by
    by_contra he
    exact behind ht hu hne ht₁ hu₁ hy₁ ho h₂ hp ht₂ hu₂ (hi.vertex hy he)
  exact hxy (a.trans b.symm)

theorem no_visible (hg : General P) (hi : SingleInterior P z) (hp : p ∈ P)
    (ho : ‖p‖ ≠ 1) (hn : 0 < n) (he : Even n) (hm : (roots n \ P).card ≤ 1)
    (ha : roots n ⊆ P ∨ -p ∈ P) (ht : Touch p t) (hu : Touch p u) (hne : t ≠ u)
    (ht₁ : t ∈ roots n) (hu₁ : u ∈ roots n)
    (hx : x ∈ P) (hx₁ : x ∈ roots n) (h₁ : 1 < (x*conj p).re) : False := by
  let y := t*u/x
  have hy : y ∈ roots n := by
    unfold y
    rw [div_eq_mul_inv]
    exact mul_mem_roots hn (mul_mem_roots hn ht₁ hu₁) (inv_mem_roots hn hx₁)
  have htu := roots_unit hn ht₁
  have huu := roots_unit hn hu₁
  have hxu := roots_unit hn hx₁
  have hyu := roots_unit hn hy
  have hxa : -x ∈ P ∨ -p ∈ P :=
    ha.imp_left (fun h => h (by rwa [mem_roots hn,he.neg_pow,← mem_roots hn]))
  have hax := ht.axis_eq hu hne
  have hxy : x ≠ y := by
    intro e
    have hsq : x^2 = t*u := by rw [pow_two]; exact eq_div_iff (unit_ne hxu) |>.mp e
    exact axis_forbidden hg hp ho hx hxu hxa
      (norm_pos_iff.mp (zero_lt_one.trans (ht.outside htu ho))) (by rwa [hsq])
  have h₂ : 1 < (y*conj p).re := by
    have he' : y*conj p = p*conj x := by
      unfold y
      rw [div_eq_mul_inv,mul_right_comm,hax,inv_eq_of_mul_eq_one_right (unit_conj hxu)]
    rwa [he',proj_swap]
  have htr := (contact htu).mp ht
  have hur := (contact huu).mp hu
  rcases other_side hn he hm ha with hh|⟨hp',hh⟩
  · exact no_pair hi hp ho ht hu hne htu huu (hh _ ht₁ htr.ge) (hh _ hu₁ hur.ge)
      (hh _ hx₁ h₁.le) (hh _ hy h₂.le) hxu hyu h₁ h₂ hxy
  exact no_pair hi hp' (by rwa [norm_neg]) ht.neg hu.neg (neg_injective.ne hne)
    (by rwa [norm_neg]) (by rwa [norm_neg]) (hh _ ht₁ htr.ge) (hh _ hu₁ hur.ge)
    (hh _ hx₁ h₁.le) (hh _ hy h₂.le) (by rwa [norm_neg]) (by rwa [norm_neg])
    (by rwa [map_neg,neg_mul_neg]) (by rwa [map_neg,neg_mul_neg]) (neg_injective.ne hxy)


theorem furthest (hg : General P) (hz : z ∈ P) (hz' : z ≠ 0)
    (h : ∀ y ∈ P, ‖y‖ ≤ ‖z‖) : Vertex P z := by
  apply vertex_axis hg hz hz'
  intro y hy
  apply (abs_le.mp (abs_re_le_norm (y*conj z))).2.trans
  rw [norm_mul,norm_conj,Complex.mul_conj',← ofReal_pow,ofReal_re,pow_two]
  exact mul_le_mul_of_nonneg_right (h _ hy) (norm_nonneg _)

theorem full_impossible (hg : General P) (hi : SingleInterior P z)
    (hp : p ∈ P) (hn : 0 < n) (he : Even n)
    (hm : (roots n \ P).card ≤ 1) (ha : roots n ⊆ P ∨ -p ∈ P)
    (hS : Saturated (roots n) p n)
    (hall : ∀ x ∈ P, x ∈ roots n ∨ x = p ∨ x = -p) : False := by
  obtain ⟨t,ht,u,hu,hne,ht',hu'⟩ := hS.contacts
  have hlarge := ht'.outside (roots_unit hn ht) hS.off
  have hbound (y : ℂ) (hy : y ∈ P) : ‖y‖ ≤ ‖p‖ := by
    rcases hall _ hy with h|rfl|rfl
    · rw [roots_unit hn h]
      exact hlarge.le
    · exact le_rfl
    exact (norm_neg _).le
  have hz : z ∈ roots n := by
    refine (hall z hi.1).resolve_right ?_
    intro h
    have heq : ‖z‖ = ‖p‖ := h.elim (fun e => by rw [e]) (fun e => by rw [e,norm_neg])
    have hz0 := norm_pos_iff.mp (zero_lt_one.trans (hlarge.trans_eq heq.symm))
    exact hi.not_vertex (furthest hg hi.1 hz0 (fun y hy => (hbound y hy).trans_eq heq.symm))
  have hzu := roots_unit hn hz
  have hneg (x : ℂ) (hx : x ∈ roots n) : -x ∈ roots n := by
    rwa [mem_roots hn,he.neg_pow,← mem_roots hn]
  apply hi.not_vertex
  apply vertex_axis hg hi.1 (unit_ne hzu)
  intro y hy
  rw [unit_conj hzu,one_re,proj_swap]
  rcases hall _ hy with h|rfl|rfl
  · have := (abs_le.mp (projection_le hzu (conj y))).2
    rwa [norm_conj,roots_unit hn h] at this
  · exact le_of_not_gt (no_visible hg hi hp hS.off hn he hm ha ht' hu' hne ht hu hi.1 hz)
  have hma : roots n ⊆ P ∨ -(-p) ∈ P := Or.inr (by rwa [neg_neg])
  exact le_of_not_gt (no_visible hg hi hy (by rw [norm_neg]; exact hS.off) hn he hm hma
    ht'.neg hu'.neg (neg_injective.ne hne) (hneg t ht) (hneg u hu) hi.1 hz)

theorem Saturated.not_even {A : Finset ℂ} (h : Saturated A p n) (hp : p ∈ P)
    (hg : General P) (hi : SingleInterior P z) (ha : A ⊆ P ∨ -p ∈ P)
    (hm : (A \ P).card ≤ 1) (hl : 40 < n)
    (hall : ∀ x ∈ P, x ∈ roots n ∨ x = p ∨ x = -p) : ¬Even A.card := by
  intro he
  have hf := h.even_full hp hi ha hm hl he
  have hn := h.pos
  rw [hf] at h ha hm he
  rw [card_roots hn] at he
  exact full_impossible hg hi hp hn he hm ha h hall

end Chord

end Directions
