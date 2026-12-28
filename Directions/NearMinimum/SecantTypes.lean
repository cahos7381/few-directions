module

public import Directions.NearMinimum.SecantEnds

/-!
# Diameters and non-diametral secants

The axial pair exists precisely for even order and even step. A
non-diametral pair has a distinct image in the axis of symmetry.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord Apex Twin

namespace Solo

variable {h r : ℕ} {x y p : ℂ}

/-- The ends nearer p of the diametral secants. -/
def axial (h : ℕ) (p : ℂ) := (heads h p).filter (fun x => partner p x = -x)

/-- The ends nearer p of the non-diametral secants. -/
def lateral (h : ℕ) (p : ℂ) := (heads h p).filter (fun x => partner p x ≠ -x)

theorem parts (h : ℕ) (p : ℂ) : heads h p = axial h p ∪ lateral h p :=
  (filter_union_filter_not_eq (fun x => partner p x = -x) (heads h p)).symm

theorem separate (h : ℕ) (p : ℂ) : Disjoint (axial h p) (lateral h p) :=
  disjoint_left.mpr (fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2)

theorem mirror_proj (hp : p ≠ 0) (x : ℂ) :
    (mirror p x * conj p).re = (x*conj p).re := by
  rw [mirror,mul_right_comm,show code p * conj p = p from (reflect_mul hp one_ne_zero).2,proj_swap]

theorem mirror_div (p : ℂ) (hu : ‖x‖ = 1) : mirror p x = code p / x :=
  (eq_div_iff (unit_ne hu)).mpr (by rw [mul_comm,mirror_product p hu])

theorem mirror_invol (hp : p ≠ 0) (x : ℂ) : mirror p (mirror p x) = x := by
  rw [mirror,mirror,map_mul,conj_conj,←mul_assoc,unit_conj (code_norm hp),one_mul]

theorem mirror_map (hp : p ≠ 0) : Function.Injective (mirror p) :=
  (show Function.Involutive (mirror p) from mirror_invol hp).injective

theorem External.mirror_mem (e : External h p) (ha : code p ∈ roots h) (hx : x ∈ roots h) :
    mirror p x ∈ roots h := mul_mem_roots e.pos ha (Phase.conj_root e.pos hx)

theorem External.exchange (e : External h p) (hx : x ∈ heads h p) :
    partner p (mirror p x) = mirror p (partner p x) := by
  obtain ⟨hx,_,hy⟩ := mem_heads.mp hx
  have hu := roots_unit e.pos hx
  have hv := roots_unit e.pos hy
  have hc := (through_partner hu e.off).reflect e.nz (unit_ne hu) (unit_ne hv)
  rw [←mirror_div _ hu,←mirror_div _ hv] at hc
  exact hc.partner_eq (by rw [mirror,norm_mul,code_norm e.nz,norm_conj,hu,one_mul]) e.off

theorem External.mirror_head (e : External h p) (ha : code p ∈ roots h) (hx : x ∈ heads h p) :
    mirror p x ∈ heads h p := by
  rw [mem_heads,e.exchange hx,mirror_proj e.nz]
  obtain ⟨h₁,h₂,h₃⟩ := mem_heads.mp hx
  exact ⟨e.mirror_mem ha h₁,h₂,e.mirror_mem ha h₃⟩

theorem External.axis_iff (e : External h p) (hx : x ∈ heads h p) :
    x ∈ axial h p ↔ mirror p x = x := by
  have hu := roots_unit e.pos (mem_heads.mp hx).1
  have hz : conj p ≠ 0 := by simpa using e.nz
  have hi : mirror p x = x ↔ x^2 * conj p = p := by
    rw [←mul_right_inj' (unit_ne hu),mirror_product p hu,←sq,code,div_eq_iff hz,eq_comm]
  rw [hi,axial,mem_filter,and_iff_right hx]
  constructor
  · intro he
    have hc := through_partner hu e.off
    rw [he,Through] at hc
    linear_combination -hc
  intro he
  exact Chord.Through.partner_eq (by unfold Through;linear_combination -he) hu e.off

theorem External.lateral_pair (e : External h p) (ha : code p ∈ roots h)
    (hx : x ∈ lateral h p) : mirror p x ∈ lateral h p ∧ mirror p x ≠ x := by
  obtain ⟨hh,hn⟩ := mem_filter.mp hx
  have hne : mirror p x ≠ x := fun h => hn (mem_filter.mp ((e.axis_iff hh).mpr h)).2
  refine ⟨mem_filter.mpr ⟨e.mirror_head ha hh,fun h => hn ?_⟩,hne⟩
  apply mirror_map e.nz
  rw [←e.exchange hh,h]
  simp [mirror]

end Solo

namespace Twin.Short

open Solo

variable {h r : ℕ} {x : ℂ}

theorem external (a : Short h r) : External h (pole h r) := ⟨a.pos,a.radius⟩

theorem axis_code (a : Short h r) : code (pole h r) = edge h^r := by
  rw [a.first.code_eq a.last a.different a.external.nz,one_mul]

theorem axis_root (a : Short h r) : code (pole h r) ∈ roots h := by
  rw [a.axis_code];exact edge_pow a.pos r

theorem axial_iff (a : Short h r) :
    x ∈ axial h (pole h r) ↔ Even h ∧ Even r ∧ x = bisector h r := by
  let p := pole h r
  have hu := a.external
  constructor
  · intro hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨hx',hp,hy⟩ := mem_heads.mp h₁
    rw [h₂] at hy
    have he : Even h := by
      by_contra hh
      rw [mem_roots a.pos,(Nat.not_even_iff_odd.mp hh).neg_pow,(mem_roots a.pos).mp hx'] at hy
      norm_num at hy
    have hsq := mirror_product p (roots_unit a.pos hx')
    rw [(hu.axis_iff h₁).mp hx,←sq,a.axis_code] at hsq
    have g : Gap h r x := ⟨a,he,hx',hsq⟩
    refine ⟨he,g.odd_impossible,g.either.resolve_right ?_⟩
    intro h
    rw [h,neg_mul,neg_re] at hp
    linarith [bisector_proj a]
  rintro ⟨he,he',rfl⟩
  have hb := axial_mem a he'
  have hc : Through p (bisector h r) (-(bisector h r)) := by
    have ha := a.first.axis_eq a.last a.different
    rw [one_mul,←step_bisector a.pos] at ha
    unfold Through
    linear_combination -ha
  have hv := hc.partner_eq a.unit hu.off
  exact mem_filter.mpr ⟨mem_heads.mpr ⟨hb,bisector_proj a,by rw [hv];exact Moving.neg_root a.pos he hb⟩,hv⟩

theorem axial_card (a : Short h r) :
    (axial h (pole h r)).card = if Even h ∧ Even r then 1 else 0 := by
  split
  next he =>
    rw [show axial h (pole h r) = {bisector h r} by ext x;simp [a.axial_iff,he.1,he.2],card_singleton]
  next he =>
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ hx =>
      he ⟨(a.axial_iff.mp hx).1,(a.axial_iff.mp hx).2.1⟩)

end Twin.Short

end Directions
