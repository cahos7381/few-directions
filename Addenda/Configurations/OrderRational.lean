module

public import Addenda.Configurations.OrderHex

/-!
# Common directions for two rational observations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

theorem marks_real (hp : conj p = p) (hx : x ∈ marks p) : conj x = x := by
  simp only [marks,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp [hp]

theorem mark_ne (hz : conj z ≠ z) (hp : conj p = p) : conj (z-p) ≠ 0 := by
  rw [map_ne_zero,sub_ne_zero]
  exact fun h => hz (by rw [h,hp])

theorem mark_inj (hz : conj z ≠ z) (hp : conj p = p) (hq : conj q = q)
    (he : fan p z = fan q z) : p = q := by
  rw [fan,fan,code,code,div_eq_div_iff (mark_ne hz hp) (mark_ne hz hq),
    map_sub,map_sub,hp,hq] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  linear_combination -he

theorem mark_ne_one (hz : conj z ≠ z) (hp : conj p = p) : fan p z ≠ 1 := by
  rw [fan,code,Ne,div_eq_one_iff_eq (mark_ne hz hp),map_sub,hp]
  exact fun he => hz (sub_left_inj.mp he).symm

theorem card_hex (hp : conj p = p) (hq : conj q = q)
    (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1) :
    (common 6 p q).card = (marks p ∩ marks q).card+1 := by
  have hz := Apex.edge_root (by decide : 0 < 6)
  have hn := (hex_shape hz).2.2.2.2
  let f := fun t => fan t (Apex.edge 6)
  have hr {x : ℂ} (hx : x ∈ (↑(marks p) ∪ ↑(marks q) : Set ℂ)) : conj x = x :=
    hx.elim (marks_real hp) (marks_real hq)
  have hi : Set.InjOn f (↑(marks p) ∪ ↑(marks q)) :=
    fun _ hx _ hy => mark_inj hn (hr hx) (hr hy)
  have hne : 1 ∉ (marks p ∩ marks q).image f := by
    intro he
    obtain ⟨x,hx,h⟩ := mem_image.mp he
    exact mark_ne_one hn (marks_real hp (mem_inter.mp hx).1) h
  rw [common,hex_image hz hp ho,hex_image hz hq ho',←insert_inter_distrib,
    ←image_inter_of_injOn _ _ hi,card_insert_of_notMem hne,card_image_of_injOn]
  exact hi.mono (fun _ hx => Or.inl (mem_inter.mp hx).1)

theorem mem_marks : x ∈ marks p ↔ x^2 = p^2 ∨ (1-x)^2 = p^2 := by
  simp only [marks,mem_insert,mem_singleton,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (rfl|rfl|rfl|rfl) <;> simp
  rintro ((h|h)|(h|h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by linear_combination -h)))
  exact Or.inr (Or.inr (Or.inr (by linear_combination -h)))


def link (p q : ℂ) : Prop := (p+q)^2 = 1 ∨ (p-q)^2 = 1

def middle (p q : ℂ) := (1+p^2-q^2)/2

theorem mark_pair : x^2 = p^2 ∧ (1-x)^2 = q^2 ↔ x = middle p q ∧ link p q := by
  have he : link p q ↔ ((p+q)^2-1)*((p-q)^2-1) = 0 := by
    rw [link,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  rw [he,middle]
  constructor
  · rintro ⟨hp,hq⟩
    have hm : x = (1+p^2-q^2)/2 := by linear_combination (hp-hq)/2
    refine ⟨hm,?_⟩
    rw [hm] at hp
    linear_combination 4*hp
  rintro ⟨rfl,h⟩
  constructor <;> linear_combination h/4

theorem marks_inter (hd : p^2 ≠ q^2) :
    x ∈ marks p ∩ marks q ↔ (x = middle p q ∨ x = middle q p) ∧ link p q := by
  rw [mem_inter,mem_marks,mem_marks]
  have h : link q p ↔ link p q := by rw [link,link,add_comm q,sub_sq_comm q]
  have h' := mark_pair (x := x) (p := q) (q := p)
  rw [h] at h'
  have h'' := mark_pair (x := x) (p := p) (q := q)
  grind

theorem count_rational (b : Base 6 p q) :
    (wheel 1 p ∩ wheel 1 q).ncard = 1 ∧ ¬link p q ∨
    (wheel 1 p ∩ wheel 1 q).ncard = 3 ∧ link p q := by
  rw [(wheel_count b.pos b.off b.off' b.sixth_cut).2,card_hex b.realL b.realR b.off b.off']
  by_cases hh : link p q
  · have he : marks p ∩ marks q = {middle p q,middle q p} := by
      ext x
      rw [marks_inter b.apart,mem_insert,mem_singleton,and_iff_left hh]
    have hn : middle p q ≠ middle q p := by
      intro h
      apply b.apart
      unfold middle at h
      linear_combination h
    exact Or.inr ⟨by rw [he,card_pair hn],hh⟩
  have he : marks p ∩ marks q = ∅ := by
    ext x
    rw [marks_inter b.apart]
    simp [hh]
  exact Or.inl ⟨by rw [he,card_empty],hh⟩

end Conductor

end Directions
