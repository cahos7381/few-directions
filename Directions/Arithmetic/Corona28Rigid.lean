module

public import Directions.Margin.ChordMapLinear
public import Directions.NearMinimum.PhaseRigid
public import Directions.Occupancy.Chart

/-!
# Detecting rotations from projectively equivalent sets of directions

Direction codes are points on the unit circle. If two finite code sets
each have zero sum, any projective equivalence between them acts on the
codes by a rotation or reflection. In particular the maximal rotation
order of a union of regular orbits is determined intrinsically.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

variable {P Q R D E : Finset ℂ} {h k : ℕ} {a b c z : ℂ} {F : PlaneMap}

/-- Equivalence of the *sets* of parallel classes. Incidences, point counts
and multiplicities of directions are discarded. -/
def Aligned (P Q : Finset ℂ) : Prop := ∃ F : PlaneMap, lines (P.image F) = lines Q

/-- Invariance under rotations by all h-th roots of unity. -/
def Periodic (D : Finset ℂ) (h : ℕ) : Prop :=
  ∀ c ∈ roots h, ∀ z ∈ D, c*z ∈ D

/-- The prescribed subgroup is the full group of rotational symmetries. -/
def Exact (D : Finset ℂ) (h : ℕ) : Prop :=
  ∀ c : ℂ, (∀ z ∈ D, c*z ∈ D) ↔ c ∈ roots h

/-- Ordinary circle congruence of direction codes. -/
def Congruent (D E : Finset ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖=1 ∧ (D.image (c*·) = E ∨ D.image (fun z => c*conj z) = E)

theorem Exact.periodic (hs : Exact D h) : Periodic D h := fun c hc => (hs c).mpr hc

theorem Periodic.balance (hs : Periodic D h) (hh : 2 ≤ h) : ∑ z ∈ D, z = 0 := by
  have hp : 0<h := by omega
  obtain ⟨c,hc,hne⟩ : ∃ c∈roots h, c≠1 := by
    by_contra! e
    have hsub : roots h ⊆ {(1:ℂ)} := fun c hc => mem_singleton.mpr (e c hc)
    have := card_le_card hsub
    rw [card_roots hp,card_singleton] at this
    omega
  have hi := mul_right_injective₀ (unit_ne (roots_unit hp hc))
  have hD : D.image (c*·) = D := eq_of_subset_of_card_le (image_subset_iff.mpr (hs c hc))
    (by rw [card_image_of_injective _ hi])
  have hsum : ∑ z ∈ D, z = c * ∑ z ∈ D, z := by
    calc
      _ = ∑ z ∈ D.image (c*·), z := by rw [hD]
      _ = _ := by rw [sum_image hi.injOn,mul_sum]
  exact (mul_eq_zero.mp (show (1-c) * (∑ z ∈ D, z) = 0 by
    rw [sub_mul,one_mul,sub_eq_zero];exact hsum)).resolve_left (sub_ne_zero.mpr hne.symm)

theorem lines_sub_iff : lines P ⊆ lines Q ↔ codes P ⊆ codes Q := by
  constructor
  · intro h z hz
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hz
    have ha : ray (x-y) ∈ lines P :=
      mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩
    obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp (h ha)
    obtain ⟨hu,hv,huv⟩ := mem_offDiag.mp hu
    exact mem_codes.mpr ⟨u,hu,v,hv,huv,
      (ray_eq_iff (sub_ne_zero.mpr huv) (sub_ne_zero.mpr hxy)).mp e⟩
  intro h z hz
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hx
  obtain ⟨u,hu,v,hv,huv,e⟩ := mem_codes.mp (h (code_sub_mem hx hy hxy))
  exact mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,huv⟩,
    (ray_eq_iff (sub_ne_zero.mpr huv) (sub_ne_zero.mpr hxy)).mpr e⟩

theorem lines_eq_iff : lines P = lines Q ↔ codes P = codes Q := by
  rw [Subset.antisymm_iff,lines_sub_iff,lines_sub_iff,Subset.antisymm_iff]

open Chord

/-- Real-linear maps act by a fractional transformation on direction codes. -/
def action (F : PlaneMap) (z : ℂ) : ℂ :=
  (hol F*z + anti F) / (conj (hol F) + conj (anti F)*z)

theorem formula (F : PlaneMap) {x y : ℂ} (h : x≠y) :
    action F (code (x-y)) = code (F x-F y) ∧
      (conj (hol F) + conj (anti F)*code (x-y)) ≠ 0 := by
  have hx : conj (x-y) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr h
  have hy : conj (F x-F y) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr (F.injective.ne h)
  have he : hol F*code (x-y) + anti F = (F x-F y)/conj (x-y) := by
    rw [code,map_diff,←map_sub]
    field_simp
  have hd : conj (hol F) + conj (anti F)*code (x-y) = conj (F x-F y)/conj (x-y) := by
    rw [code,map_diff,←map_sub,map_add,map_mul,map_mul,conj_conj]
    field_simp
  refine ⟨?_,by rw [hd];exact div_ne_zero hy hx⟩
  rw [action,he,hd,code]
  field_simp

theorem codes_move (F : PlaneMap) (P : Finset ℂ) :
    codes (P.image F) = (codes P).image (action F) := by
  rw [codes_affine,codes,image_image]
  exact image_congr fun _ h => (formula F (mem_offDiag.mp h).2.2).1.symm

theorem codes_unit (hz : z∈codes P) : ‖z‖=1 := by
  obtain ⟨_,_,_,_,hxy,rfl⟩ := mem_codes.mp hz
  exact code_norm (sub_ne_zero.mpr hxy)

theorem action_inj (F : PlaneMap) (P : Finset ℂ) :
    Set.InjOn (action F) ↑(codes P) :=
  card_image_iff.mp (by rw [←codes_move,card_codes_affine])

theorem action_identity (F : PlaneMap) (hz : z∈codes P) :
    conj (hol F) * action F z + conj (anti F) * (z * action F z) = hol F*z + anti F := by
  obtain ⟨x,_,y,_,hne,rfl⟩ := mem_codes.mp hz
  rw [←mul_assoc,←add_mul,action,mul_div_cancel₀ _ (formula F hne).2]

/-- An average of unit complex numbers can have norm one only when
every summand equals that average. -/
theorem extreme {f : ℂ → ℂ} (hu : ∀ z∈D, ‖f z‖=1) (hc : ‖c‖=1)
    (h : ∑ z∈D, f z = D.card*c) : ∀ z∈D, f z=c := by
  let g := fun z => f z * conj c
  have hg (z : ℂ) (hz : z∈D) : ‖g z‖=1 := by
    rw [show g z = _ from rfl,norm_mul,hu z hz,norm_conj,hc,mul_one]
  have hh : ∑ z∈D, g z = (D.card : ℂ) := by
    unfold g
    rw [←sum_mul,h,mul_assoc,unit_conj hc,mul_one]
  have hh' : ∑ z∈D, (g z).re = (D.card : ℝ) := by
    rw [←re_sum,hh,natCast_re]
  have hzero : ∑ z∈D, (1-(g z).re) = 0 := by
    rw [sum_sub_distrib,hh',sum_const,nsmul_eq_mul,mul_one,sub_self]
  have hn (z : ℂ) (hz : z∈D) : 0 ≤ 1-(g z).re :=
    sub_nonneg.mpr ((re_le_norm _).trans_eq (hg z hz))
  intro z hz
  have hr := (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hzero z hz)).symm
  have hi : (g z).im = 0 := by
    have he : normSq (g z) = 1 := by rw [normSq_eq_norm_sq,hg z hz,one_pow]
    rw [normSq_apply,hr,one_mul] at he
    exact mul_self_eq_zero.mp (by linarith : (g z).im * (g z).im = 0)
  have ht : g z = 1 := Complex.ext hr hi
  exact mul_right_cancel₀ (by simpa using unit_ne hc : conj c ≠ 0)
    (ht.trans (unit_conj hc).symm)

/-- The mean-zero condition on *both* sets suffices, without any regular
orbit hypothesis. This is the projective step of the inverse theorem. -/
theorem rigid (hp : ∑ z∈codes P, z=0) (hq : ∑ z∈codes (P.image F), z=0) :
    Congruent (codes P) (codes (P.image F)) := by
  rw [codes_move] at hq ⊢
  rw [sum_image (action_inj F P)] at hq
  by_cases hb : anti F = 0
  · have ha : hol F ≠ 0 := by
      intro e
      have hn := sub_ne_zero.mpr (F.injective.ne one_ne_zero)
      rw [map_diff,e,hb] at hn
      simp at hn
    refine ⟨code (hol F),code_norm ha,.inl (image_congr fun z _ => ?_)⟩
    rw [action,hb,code]
    simp only [map_zero,zero_mul,add_zero,div_mul_eq_mul_div]
  have hh := sum_congr (s₁:=codes P) rfl (fun z hz => action_identity F hz)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,hq,hp,mul_zero,mul_zero,
      zero_add,zero_add,sum_const,nsmul_eq_mul] at hh
  have hu : ∀ z∈codes P, ‖z * action F z‖=1 := by
    intro z hz
    have ht : action F z ∈ codes (P.image F) := by rw [codes_move];exact mem_image_of_mem _ hz
    rw [norm_mul,codes_unit hz,codes_unit ht,mul_one]
  have hc : ∑ z∈codes P, z * action F z = (codes P).card * code (anti F) := by
    rw [code,←mul_div_assoc,eq_div_iff (by simpa using hb : conj (anti F) ≠ 0),mul_comm]
    exact hh
  refine ⟨code (anti F),code_norm hb,.inr (image_congr fun z hz => ?_)⟩
  rw [←extreme hu (code_norm hb) hc z hz,mul_comm z,mul_assoc,unit_conj (codes_unit hz),mul_one]

theorem Aligned.witness (h : Aligned P Q) : ∃ F : PlaneMap, Directions.codes (P.image F) = Directions.codes Q := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,lines_eq_iff.mp hF⟩

theorem Aligned.change (h : Aligned P Q) (F G : PlaneMap) : Aligned (P.image F) (Q.image G) := by
  obtain ⟨L,hL⟩ := h.witness
  refine ⟨F.symm.trans (L.trans G),lines_eq_iff.mpr ?_⟩
  change codes ((P.image F).image (G ∘ L ∘ F.symm)) = _
  rw [←image_image,←image_image,image_affine_symm,codes_move G,hL,←codes_move]

theorem aligned_change (F G : PlaneMap) :
    Aligned (P.image F) (Q.image G) ↔ Aligned P Q := by
  refine ⟨fun h => ?_,fun h => h.change F G⟩
  simpa only [image_affine_symm] using h.change F.symm G.symm

theorem Congruent.aligned (hs : Congruent (codes P) (codes Q)) : Aligned P Q := by
  obtain ⟨c,hc,h⟩ := hs
  obtain ⟨u,rfl⟩ := Phase.root_exists (by decide : 0<2) (unit_ne hc)
  have hu : ‖u‖=1 := (pow_left_inj₀ (norm_nonneg u) zero_le_one (by decide : 2≠0)).mp
    (by rw [←norm_pow,hc,one_pow])
  rcases h with ha|ha
  · refine ⟨Symmetry.rotation u,lines_eq_iff.mpr ?_⟩
    rw [codes_affine,←ha,codes,image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,Symmetry.rotation_apply (unit_ne hu),←mul_sub,code_mul,code_unit hu]
  refine ⟨Symmetry.reflection u,lines_eq_iff.mpr ?_⟩
  rw [codes_affine,←ha,codes,image_image]
  apply image_congr
  intro x _
  simp only [Function.comp_apply,Symmetry.reflection_apply (unit_ne hu),←mul_sub,←map_sub,code_mul,
    code_unit hu]
  simp only [code,map_div₀]

theorem aligned_of_balance (hp : ∑ z∈codes P, z=0) (hq : ∑ z∈codes Q, z=0) :
    Aligned P Q ↔ Congruent (codes P) (codes Q) := by
  refine ⟨fun h => ?_,Congruent.aligned⟩
  obtain ⟨F,hF⟩ := h.witness
  rw [←hF] at hq ⊢
  exact rigid hp hq

theorem aligned_iff (hp : 2≤h) (hq : 2≤k) (hs : Periodic (codes P) h)
    (ht : Periodic (codes Q) k) :
    Aligned P Q ↔ Congruent (codes P) (codes Q) :=
  aligned_of_balance (hs.balance hp) (ht.balance hq)

theorem Congruent.symm (hc : Congruent D E) : Congruent E D := by
  obtain ⟨c,hc,he|he⟩ := hc
  · refine ⟨conj c,by rw [norm_conj,hc],.inl ?_⟩
    rw [←he,image_image]
    have h : ∀ z : ℂ, conj c * (c*z)=z := fun z => by
      rw [←mul_assoc,mul_comm (conj c),unit_conj hc,one_mul]
    simp [Function.comp_def,h]
  refine ⟨c,hc,.inr ?_⟩
  rw [←he,image_image]
  have h : ∀ z : ℂ, c * (conj c*z)=z := fun z => by
    rw [←mul_assoc,unit_conj hc,one_mul]
  simp [Function.comp_def,h]

theorem Congruent.periodic (hc : Congruent D E) (hh : 0<h) (hs : Periodic D h) :
    Periodic E h := by
  obtain ⟨c,_,he|he⟩ := hc
  · rw [←he]
    intro x hx z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_,hs x hx u hu,by rw [mul_left_comm]⟩
  rw [←he]
  intro x hx z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,hs _ (Phase.conj_root hh hx) u hu,by rw [map_mul,conj_conj,mul_left_comm]⟩

theorem Congruent.order (hc : Congruent D E) (hp : 0<h) (hq : 0<k)
    (hs : Exact D h) (ht : Exact E k) : h=k := by
  have hsub : roots h ⊆ roots k := fun z hz =>
    (ht z).mp (hc.periodic hp hs.periodic z hz)
  have hsup : roots k ⊆ roots h := fun z hz =>
    (hs z).mp (hc.symm.periodic hq ht.periodic z hz)
  rw [←card_roots hp,Subset.antisymm hsub hsup,card_roots hq]

theorem Aligned.order (ha : Aligned P Q) (hp : 2≤h) (hq : 2≤k)
    (hs : Exact (codes P) h) (ht : Exact (codes Q) k) : h=k :=
  ((aligned_iff hp hq hs.periodic ht.periodic).mp ha).order (by omega) (by omega) hs ht

end Directions.Corona
