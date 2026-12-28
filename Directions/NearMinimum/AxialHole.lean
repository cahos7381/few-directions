module

public import Directions.NearMinimum.SoloRigid
public import Directions.NearMinimum.OddInterior

/-!
# One missing vertex on the axis of the tangents

In a regular even polygon with an even step, exactly two vertices
lie on the polar axis. Deleting one gives general position away
from a right angle. Only deletion of the far one gives odd interior size.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo

open Twin Chord Apex

variable {h r k n : ℕ} {p x t : ℂ} {A : Finset ℂ}

def cut (h r : ℕ) (x : ℂ) := insert (pole h r) ((roots h).erase x)

def far (n k : ℕ) := cut n (k+1) (-(bisector n (k+1)))

theorem axial_mem (a : Short h r) (he : Even r) : bisector h r ∈ roots h := by
  obtain ⟨j,hj⟩ := he
  rw [bisector,hj,←two_mul,pow_mul,square_edge a.pos]
  exact edge_pow a.pos j

theorem bisector_proj (a : Short h r) : 1 < (bisector h r * conj (pole h r)).re := by
  rw [Short.projection,unit_conj a.unit,one_re,lt_div_iff₀ a.re_pos,one_mul]
  exact a.re_lt

structure Gap (h r : ℕ) (x : ℂ) : Prop extends Short h r where
  even : Even h
  mem : x ∈ roots h
  axis : x^2 = edge h^r

namespace Gap

theorem odd_impossible (a : Gap h r x) : Even r := by
  by_contra h
  exact no_axis_square a.pos a.even (Nat.not_even_iff_odd.mp h) a.mem a.axis

theorem either (a : Gap h r x) : x = bisector h r ∨ x = -bisector h r := by
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (a.axis.trans (step_bisector a.pos).symm)

theorem opposite_mem (a : Gap h r x) : -x ∈ (roots h).erase x :=
  mem_erase.mpr ⟨fun e => unit_ne (roots_unit a.pos a.mem) (neg_eq_self.mp e),
    Moving.neg_root a.pos a.even a.mem⟩

theorem not_touch (a : Gap h r x) : ¬Touch (pole h r) x := by
  rw [contact (roots_unit a.pos a.mem)]
  have hh := bisector_proj a.toShort
  rcases a.either with e|e
  · rw [e];exact hh.ne'
  rw [e,neg_mul,neg_re]
  linarith

theorem kept (a : Gap h r x) (ht : t ∈ roots h) (ht' : Touch (pole h r) t) :
    t ∈ (roots h).erase x := mem_erase.mpr ⟨fun e => a.not_touch (e ▸ ht'),ht⟩

theorem not_mem (a : Gap h r x) : pole h r ∉ (roots h).erase x :=
  fun h => a.radius.ne' (roots_unit a.pos (mem_erase.mp h).2)

theorem card (a : Gap h r x) : (cut h r x).card = h := by
  rw [cut,card_insert_of_notMem a.not_mem,card_erase_of_mem a.mem,card_roots a.pos]
  have := a.pos;omega

theorem general (a : Gap h r x) (hqr : h ≠ 4*r) : General (cut h r x) := by
  have hu : Phase.UnitSet ((roots h).erase x) := fun _ hx => roots_unit a.pos (mem_erase.mp hx).2
  apply Filling.general_fan hu
  intro y hy z hz he
  by_contra hn
  have hc := secant_of_fan a.radius.ne' (hu _ hy) (hu _ hz) hn he
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  obtain ⟨hz',hz⟩ := mem_erase.mp hz
  rcases a.first.dichotomy a.last a.different hc hn a.pos (one_mem_roots a.pos)
      (edge_pow a.pos r) hy hz with e | ⟨ht,_⟩
  · have hs := a.first.axis a.last a.different (x := y) (by rwa [show -y = z by rw [e,neg_neg]])
    rw [one_mul,←a.axis] at hs
    exact hz' (neg_inj.mp (e.symm.trans ((sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left hy')))
  rw [one_pow] at ht
  exact hqr ((quarter_order a.toShort).mp (by linear_combination ht))

theorem inner_eq (a : Gap h r x) (hg : General (cut h r x)) :
    innerPoints (cut h r x) = (arc h (pole h r)).erase x := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := a.contacts
  have hi := a.kept ht ht'
  have hj := a.kept hu hu'
  have hs : (roots h).erase x ⊆ cut h r x := subset_insert ..
  have hp : pole h r ∈ cut h r x := mem_insert_self ..
  ext z
  constructor
  · intro hz
    have hne := inner_not_vertex hz
    rcases mem_insert.mp (mem_inner.mp hz).1 with rfl|hz
    · exfalso
      apply hne (furthest hg hp (norm_pos_iff.mp (zero_lt_one.trans a.radius)) ?_)
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact le_rfl
      rw [roots_unit a.pos (mem_erase.mp hy).2]
      exact a.radius.le
    obtain ⟨hz',hzm⟩ := mem_erase.mp hz
    refine mem_erase.mpr ⟨hz',mem_arc.mpr ⟨hzm,?_⟩⟩
    by_contra! hl
    apply hne (Moving.unit_visible hg (hs (mem_erase.mpr ⟨hz',hzm⟩)) (roots_unit a.pos hzm) ?_)
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact Or.inr hl
    exact Or.inl (roots_unit a.pos (mem_erase.mp hy).2)
  intro hz
  obtain ⟨he,hz⟩ := mem_erase.mp hz
  obtain ⟨hz,hl⟩ := mem_arc.mp hz
  have hm := hs (mem_erase.mpr ⟨he,hz⟩)
  refine mem_inner.mpr ⟨hm,?_⟩
  by_contra he'
  exact behind ht' hu' hn (roots_unit a.pos ht) (roots_unit a.pos hu) (roots_unit a.pos hz)
    a.radius.ne' hl hp (hs hi) (hs hj) (hg.vertex_of_not_interior hm he'
      (hg.hull_interior (by rw [a.card];exact a.size)))

theorem inner_far (a : Gap h r x) (hg : General (cut h r x)) (he : x = -bisector h r) :
    (innerPoints (cut h r x)).card = r-1 := by
  have hx : x ∉ arc h (pole h r) := by
    intro h
    have hh := (mem_arc.mp h).2
    rw [he,neg_mul,neg_re] at hh
    linarith [bisector_proj a.toShort]
  rw [a.inner_eq hg,erase_eq_of_notMem hx,a.pieces]

theorem unique_odd (a : Gap h r x) (hg : General (cut h r x)) (hc : (cut h r x).card = n)
    (hk : (innerPoints (cut h r x)).card = k) (ho : Odd k) : cut h r x = far n k := by
  have he : x = -bisector h r := by
    refine a.either.resolve_left ?_
    intro he
    have hx : x ∈ arc h (pole h r) := mem_arc.mpr ⟨a.mem,by rw [he];exact bisector_proj a.toShort⟩
    rw [a.inner_eq hg,card_erase_of_mem hx,a.pieces] at hk
    have h := Nat.even_iff.mp a.odd_impossible
    rw [Nat.odd_iff] at ho
    omega
  rw [a.inner_far hg he] at hk
  rw [a.card] at hc
  unfold far
  rw [←hc,show k+1 = r by have := a.start;omega,he]

end Gap


theorem Gap.count (a : Gap h r x) (hh : 4 < h) (hg : General (cut h r x)) :
    (lines (cut h r x)).card+4 = 2*h := by
  let B := (roots h).erase x
  let p := pole h r
  have hs : B ⊆ cut h r x := subset_insert ..
  have hp : p ∈ cut h r x := mem_insert_self ..
  have hc : B.card = h-1 := by rw [card_erase_of_mem a.mem,card_roots a.pos]
  have ha : OneLayer B h := OneLayer.of_dense a.pos (erase_subset ..) (by omega)
  have hl := one_layer_external hg hs hp a.radius.ne' a.pos ha
  have hi := hg.fan_injective hp hs a.not_mem
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := a.contacts
  have hcur (y) (hy : y ∈ roots h) (hc : Touch p y) : fan p y ∈ codes B := by
    rw [hc.fan_eq (roots_unit a.pos hy) a.radius.ne',ha.dirs]
    exact mem_image.mpr ⟨_,mul_mem_roots a.pos hy hy,neg_one_mul _⟩
  have he : x^2*conj p = p := by
    rw [a.axis,←one_mul (edge h^r)]
    exact a.first.axis_eq a.last a.different
  have hax : fan p (-x) ∈ codes B := by
    rw [axis_fan (roots_unit a.pos (mem_erase.mp a.opposite_mem).2) a.radius.ne'
      (by rwa [neg_sq]),ha.dirs]
    exact mem_image.mpr ⟨-((-x)^2),Moving.neg_root a.pos a.even (by rw [neg_sq,a.axis]
                                                                    exact edge_pow a.pos _),
      by rw [neg_one_mul,neg_neg]⟩
  have hnt : ¬Touch p (-x) := by
    intro e
    unfold Touch at e
    have he' : p = -x := by linear_combination (e-he)/2
    exact a.radius.ne' (by change ‖p‖ = 1;rw [he',norm_neg,roots_unit a.pos a.mem])
  have hsub : ({-x,t,u} : Finset ℂ) ⊆ B :=
    insert_subset a.opposite_mem (insert_subset (a.kept ht ht') (singleton_subset_iff.mpr (a.kept hu hu')))
  have hsub' : ({-x,t,u} : Finset ℂ).image (fan p) ⊆ codes B ∩ B.image (fan p) := by
    apply subset_inter _ (image_mono _ hsub)
    apply image_subset_iff.mpr
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact hax
    · exact hcur _ ht ht'
    · exact hcur _ hu hu'
  have hb := card_le_card hsub'
  have hex : -x ∉ ({t,u} : Finset ℂ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => hnt (e.symm ▸ ht'),fun e => hnt (e.symm ▸ hu')⟩
  rw [card_image_of_injOn (hi.mono (coe_subset.mpr hsub)),card_insert_of_notMem hex,card_pair hn] at hb
  have hsum := card_union_add_card_inter (codes B) (B.image (fan p))
  rw [card_image_of_injOn hi,ha.card a.pos,←codes_insert a.not_mem] at hsum
  rw [card_lines]
  change (codes (cut h r x)).card + (codes B ∩ B.image (fan p)).card = _ at hsum
  omega

theorem far_gap (hn : 4*k+5 < n) (he : Even n) (hk : Odd k) :
    Gap n (k+1) (-(bisector n (k+1))) := by
  have a : Short n (k+1) := ⟨by omega,by omega⟩
  have h := axial_mem a (by rw [Nat.odd_iff] at hk;rw [Nat.even_iff];omega)
  exact ⟨a,he,Moving.neg_root a.pos he h,by rw [neg_sq,step_bisector a.pos]⟩

theorem far_class (hn : 4*k+5 < n) (he : Even n) (hk : Odd k) :
    affineClass (far n k) ∈ multiClasses n k (2*n-4) := by
  have a := far_gap hn he hk
  have hg := a.general (by omega)
  have ht := a.count (by omega) hg
  exact ⟨_,hg,a.card,by rw [a.inner_far hg rfl];omega,by omega,rfl⟩

end Solo

end Directions
