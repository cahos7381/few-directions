/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterPairSlack
/-!
# A centred fan cannot have fewer than twice as many labels as rim points
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


theorem free_even (hu : UnitSet A) (ha : AntipodeFree A) (hn : A.Nonempty)
    (hh : 0<h) (he : Even h) : 2*A.card+h ≤ 2*(fill A h).card := by
  have hi := ha.card_le (fill_sub hh A) (by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := (in_fill hh).mp hy
    exact (in_fill hh).mpr ⟨_,hx,by rw [he.neg_pow,hxy]⟩)
  obtain ⟨x,hx⟩ := hn
  have hw := card_le_card (orbit_sub hu hh hx)
  rw [card_layer hh (unit_ne (hu _ hx))] at hw
  omega

theorem free_odd (hu : UnitSet A) (ha : AntipodeFree A) (hh : 0<h) (ho : Odd h)
    (hd : (fill A h).card<A.card+h) (hx : x∈A) (hy : y∈A) : y^h ≠ -(x^h) := by
  intro he
  have hX := unit_ne (hu _ hx)
  have hY := unit_ne (hu _ hy)
  have hn : y^h ≠ x^h := fun e => pow_ne_zero _ hX (neg_eq_self.mp (he.symm.trans e))
  have hs : tip A x h ∪ (tip A y h).image (-·) ⊆ Directions.layer h x := by
    refine union_subset inter_subset_right (image_subset_iff.mpr ?_)
    intro z hz
    rw [mem_layer hh hX,ho.neg_pow,((in_tip hh hY).mp hz).2,he,neg_neg]
  have hdis : Disjoint (tip A x h) ((tip A y h).image (-·)) := by
    rw [disjoint_right]
    intro z hz hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact ha _ (tip_sub hw) (tip_sub hx)
  have hi := card_le_card hs
  rw [card_union_of_disjoint hdis,card_image_of_injective _ neg_injective,card_layer hh hX] at hi
  have := pair_hole_bound hu hh hx hy hn
  omega

theorem free_radius (hu : UnitSet A) (ha : AntipodeFree A) (hn : A.Nonempty)
    (hh : 0<h) (ho : Odd h) (hd : (fill A h).card<A.card+h) :
    2*A.card+h ≤ (halo A).card+(fill A h).card+1 := by
  obtain ⟨x,hx⟩ := hn
  have hX := unit_ne (hu _ hx)
  have hs : ray A x ∪ radial (tip A x h) ⊆ halo A :=
    union_subset_union (ray_sub hu hx) (image_mono _ tip_sub)
  have hdis : Disjoint (ray A x) (radial (tip A x h)) := by
    rw [disjoint_left]
    intro z hz hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,he⟩ := mem_image.mp hw
    have ht := congrArg (·^h) he
    rw [ho.neg_pow,pow_right_comm,((in_tip hh hX).mp hv).2,mul_pow,pow_two,←mul_neg] at ht
    exact free_odd hu ha hh ho hd hx (mem_erase.mp hy).2
      (mul_left_cancel₀ (pow_ne_zero _ hX) ht.symm)
  have hfree : AntipodeFree (tip A x h) := fun _ hu hv => ha _ (tip_sub hu) (tip_sub hv)
  have hi := card_le_card hs
  rw [card_union_of_disjoint hdis,radial_card hfree] at hi
  have := ray_card hu hx
  have := hole_bound hu hh hx
  omega

theorem Rows.endpoints (o : Rows P A M B α β) (hp : AntipodeFree P)
    (hc : (halo P).card<2*P.card) : A.card=1 ∧ B.card=1 := by
  obtain ⟨h,e⟩ := end_period o.unA o.unB o.left o.right
  have ha : AntipodeFree A := fun _ hx hy => hp _ (o.subA hx) (o.subA hy)
  have hb : AntipodeFree B := fun _ hx hy => hp _ (o.subB hx) (o.subB hy)
  have := o.cost hc
  have := e.kneser
  have := halo_lb ha
  have := halo_lb hb
  have := card_le_card (fill_sub e.pos A)
  have := card_le_card (fill_sub e.pos B)
  have ho : Odd h := by
    by_contra! h'
    have he := h'
    have := free_even o.unA ha o.left e.pos he
    have := free_even o.unB hb o.right e.pos he
    omega
  have := free_radius o.unA ha o.left e.pos ho (by omega)
  have := free_radius o.unB hb o.right e.pos ho (by omega)
  have := card_pos.mpr o.left
  have := card_pos.mpr o.right
  have := halo_lower o.unA ha
  have := halo_lower o.unB hb
  omega

theorem paired_any (o : Rows P A M B α β) (hp : AntipodeFree P) (hc : (halo P).card<2*P.card) :
    Tight P A M B α β ∧ halo P=products P∪extras A∪extras B := by
  obtain ⟨h₁,h₂⟩ := o.endpoints hp hc
  have := card_le_card o.with_centre
  have := o.combined
  have := extras_count A
  have := extras_count B
  have := o.left_le
  have := o.right_le
  have := o.card
  have := card_le_card o.fan_sub
  have := o.fan_card
  have := o.cross_le
  have := halo_lb (P:=A) (fun _ hx hy => hp _ (o.subA hx) (o.subA hy))
  have := halo_lb (P:=B) (fun _ hx hy => hp _ (o.subB hx) (o.subB hy))
  exact ⟨⟨o,(eq_of_subset_of_card_le o.fan_sub (by omega)).symm,by omega,by omega⟩,
    (eq_of_subset_of_card_le o.with_centre (by omega)).symm⟩


theorem no_centre (hu : UnitSet P) (hp : AntipodeFree P) (hn : 5≤Corona.classes P) :
    2*P.card≤(halo P).card := by
  by_contra! hc
  obtain ⟨A,M,B,α,β,o,hm⟩ := of_phases hu hn
  obtain ⟨h₀,he⟩ := paired_any o hp hc
  obtain ⟨a,b,x,y,w⟩ := h₀.walk_of_phases hm
  have ht := w.advance w.hx w.gap
  have hz : -(x^2)∈halo P := mem_union_right _ (mem_image_of_mem _ (o.subM w.hx))
  have hφ : φ (-(x^2))=φ x+φ x := by
    rw [phase_neg (by rw [norm_pow,w.unX,one_pow]),pow_two,phase_mul w.unX w.unX]
  rw [he,h₀.exactRows,Rows.fan] at hz
  simp only [mem_union] at hz
  have hl := o.mid _ w.hx
  have hi := w.gap
  have hs := w.sum
  rcases hz with (((((h|h)|h)|h)|h)|h)|h
  · linarith [o.first h]
  · rw [translate w.ha (unit_ne w.unL) h₀.fixedA] at h
    obtain ⟨z,hz,h⟩ := mem_image.mp h
    have hz' : z= -(x/(a/x)) := by
      apply mul_left_cancel₀ (unit_ne w.unL)
      rw [h,div_div_eq_mul_div,mul_neg,mul_div_cancel₀ _ (unit_ne w.unL),pow_two]
    exact hp _ (o.subM ht) (hz' ▸ o.subM hz)
  · linarith [o.third h]
  · linarith [(o.fourth h).1]
  · linarith [o.fifth h]
  · linarith [extras_phase o.unA o.low h]
  linarith [extras_phase o.unB o.high h]

end Directions.BandGap.Lift.Drop.Gram.Three
