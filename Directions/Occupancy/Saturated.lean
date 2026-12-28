module

public import Directions.Occupancy.VisibleArc

/-!
# Equality in the overlap bound

If one exceptional point and a dense subset of a regular polygon
determine at most 2a−2 directions, both contacts are present and every
missing root has a partner in the subset.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open Grid

variable {P A T : Finset ℂ} {p x y t u : ℂ} {n : ℕ}

structure Saturated (A : Finset ℂ) (p : ℂ) (n : ℕ) : Prop where
  pos : 0 < n
  sub : A ⊆ roots n
  off : ‖p‖ ≠ 1
  contacts : ∃ t ∈ A, ∃ u ∈ A, t ≠ u ∧ Touch p t ∧ Touch p u
  charge : ∀ x ∈ roots n, x ∉ A → ∃ y ∈ A, Through p x y

theorem saturated (hg : General P) (hs : A ⊆ P) (hm : p ∈ P) (hn : ‖p‖ ≠ 1)
    (hp : 0 < n) (ha : OneLayer A n) (hl : (codes P).card + 2 ≤ 2*A.card) :
    Saturated A p n := by
  have hu (t : ℂ) (ht : t ∈ A) := roots_unit hp (ha.sub ht)
  have hpa : p ∉ A := fun h => hn (hu p h)
  obtain ⟨T,ht,hc,hd⟩ := hg.fan_overlap hm hs hpa
  rw [ha.card hp] at hc
  rw [ha.dirs] at hd
  let B := T.filter fun t => ¬partner p t = t
  have hb : B ⊆ T := filter_subset ..
  have hi := injective hn hp (ht.trans ha.sub) hd
  have hx : B.image (partner p) ⊆ roots n \ A := by
    intro x hx
    obtain ⟨t, h, rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨partner_mem hp (ha.sub (ht (hb h))) (hd _ (hb h)),
      partner_missing hg hs hm hpa hu (ht (hb h)) (mem_filter.mp h).2⟩
  have hi' := card_image_of_injOn (hi.mono (show (B : Set ℂ) ⊆ T from hb))
  have hle := card_le_card hx
  have hsize := card_sdiff_add_card_eq_card ha.sub
  rw [card_roots hp] at hsize
  have hj := tangent_bound hn (fun _ hh => hu _ (ht hh))
  have he : (T.filter fun t => partner p t = t).card + B.card = T.card :=
    card_filter_add_card_filter_not _
  have hfull := eq_of_subset_of_card_le hx (by omega)
  refine ⟨hp,ha.sub,hn,?_,?_⟩
  · have hf (v : ℂ) (hv : v ∈ T.filter fun t => partner p t = t) :
        v ∈ A ∧ Touch p v := by
      obtain ⟨hvt,hv'⟩ := mem_filter.mp hv
      have hv := ht hvt
      have h := incidence (hu _ hv) (show v ≠ p from fun e => hpa (e ▸ hv))
      rw [hv'] at h
      exact ⟨hv,h⟩
    obtain ⟨t,ht',u,hu',hne⟩ := one_lt_card.mp
      (show 1 < (T.filter fun t => partner p t = t).card by omega)
    exact ⟨t,(hf _ ht').1,u,(hf _ hu').1,hne,(hf _ ht').2,(hf _ hu').2⟩
  intro x hx hn'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (hfull.symm.subset (mem_sdiff.mpr ⟨hx,hn'⟩))
  have hym := ht (hb hy)
  refine ⟨y,hym,?_⟩
  rw [Through,incidence (hu _ hym) (show y ≠ p from fun e => hpa (e ▸ hym)),add_comm]

theorem Saturated.directions (h : Saturated A p n) (ht : t ∈ A) (hu : u ∈ A)
    (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u)
    (hx : x ∈ roots n) (hxe : x ∉ A) :
    ∃ y ∈ A, Through p x y ∧ (x = -y ∨ (t^2 + u^2 = 0 ∧ x^2 + y^2 = 0)) := by
  obtain ⟨y,hy,hc⟩ := h.charge x hx hxe
  exact ⟨y,hy,hc,ht'.dichotomy hu' hn hc (fun e => hxe (e.symm ▸ hy)) h.pos
    (h.sub ht) (h.sub hu) hx (h.sub hy)⟩

theorem Saturated.neg_contact (h : Saturated A p n) (ht : t ∈ A) (hu : u ∈ A)
    (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) (he : Even n) : -t ∈ A := by
  by_contra hm
  have hx : -t ∈ roots n := by
    rw [mem_roots h.pos,he.neg_pow]
    exact (mem_roots h.pos).mp (h.sub ht)
  obtain ⟨y,hy,hc,hc'⟩ := h.directions ht hu hn ht' hu' hx hm
  have ht0 := unit_ne (roots_unit h.pos (h.sub ht))
  have hu0 := unit_ne (roots_unit h.pos (h.sub hu))
  have hneq : -t ≠ y := fun e => hm (e.symm ▸ hy)
  have no_touch (hy' : Touch p y) : False := by
    unfold Through at hc
    unfold Touch at hy'
    have eq : (-t-y)*(y*conj p-1) = 0 := by linear_combination hc-hy'
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hneq))
    have hnorm := congrArg norm hh
    rw [norm_mul,roots_unit h.pos (h.sub hy),norm_conj,one_mul,norm_one] at hnorm
    exact h.off hnorm
  rcases hc' with e|⟨h1,h2⟩
  · exact no_touch ((neg_inj.mp e) ▸ ht')
  have hyu : y^2 = u^2 := by rw [neg_sq] at h2; linear_combination h2-h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyu with e|e
  · exact no_touch (e.symm ▸ hu')
  subst y
  have hh := ht'.secant_eq hu' hn hc
  have hzero : 4*(t*u) + (t+u)^2 = 0 := by linear_combination -hh
  have hprod : t*u = 0 := by linear_combination (hzero-h1)/6
  exact mul_ne_zero ht0 hu0 hprod

theorem Saturated.holes (h : Saturated A p n) : (roots n \ A).card ≤ 6 := by
  classical
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := h.contacts
  have hp := norm_pos_iff.mp (zero_lt_one.trans (ht'.outside (roots_unit h.pos (h.sub ht)) h.off))
  let R : Finset ℂ := {-1,I,-I}
  let T (a : ℂ) := (roots n).filter fun x => Through p x (a*x)
  have bound (a : ℂ) (_ha : a ∈ R) : (T a).card ≤ 2 := by
    have eq (z : ℂ) (hz : z ∈ T a) :
        a*conj p*z^2 + (-(1+a))*z+p = 0 := by
      have hh := (mem_filter.mp hz).2
      unfold Through at hh
      linear_combination hh
    by_contra! he
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp he
    exact hp (quadratic_vanish xy xz yz (eq x hx) (eq y hy) (eq z hz)).2.2
  have sub : roots n \ A ⊆ R.biUnion T := by
    intro x hx
    obtain ⟨hx,hxe⟩ := mem_sdiff.mp hx
    obtain ⟨y,_,hc,he⟩ := h.directions ht hu hn ht' hu' hx hxe
    have ha : ∃ a ∈ R, a*x = y := by
      rcases he with e | ⟨_,e⟩
      · exact ⟨-1,by simp [R],by rw [e,neg_one_mul,neg_neg]⟩
      have hy : (I*x)^2 = y^2 := by rw [mul_pow,I_sq]; linear_combination -e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hh|hh
      · exact ⟨I,by simp [R],hh⟩
      exact ⟨-I,by simp [R],by rw [neg_mul,hh,neg_neg]⟩
    obtain ⟨a,ha,rfl⟩ := ha
    exact mem_biUnion.mpr ⟨_,ha,mem_filter.mpr ⟨hx,hc⟩⟩
  have he : R.card ≤ 3 := (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 2 bound).trans (by omega))

theorem Saturated.only_axis (h : Saturated A p n) (ht : t ∈ A) (hu : u ∈ A)
    (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) (hr : t^2+u^2 ≠ 0)
    (hx : x ∈ roots n) (hxe : x ∉ A) : -x ∈ A ∧ x^2 = t*u := by
  obtain ⟨y,hy,hc,hc'⟩ := h.directions ht hu hn ht' hu' hx hxe
  have e : x = -y := hc'.resolve_right (fun h => hr h.1)
  have h' : y = -x := by rw [e,neg_neg]
  exact ⟨h' ▸ hy,ht'.axis hu' hn (by rwa [← h'])⟩

theorem Saturated.one_hole (h : Saturated A p n) (ht : t ∈ A) (hu : u ∈ A)
    (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) (hr : t^2+u^2 ≠ 0) :
    (roots n \ A).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hxe⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hye⟩ := mem_sdiff.mp hy
  obtain ⟨_,ex⟩ := h.only_axis ht hu hn ht' hu' hr hx hxe
  obtain ⟨hy',ey⟩ := h.only_axis ht hu hn ht' hu' hr hy hye
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (ex.trans ey.symm)).resolve_right
    (fun e => hxe (e.symm ▸ hy'))

end Chord

end Directions
