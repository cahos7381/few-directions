module

public import Addenda.Configurations.Bands28Centre
public import Directions.NearMinimum.PhaseHoles

/-!
# Sharp cardinality for a prescribed arc of polygonal directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

theorem Choice.covered (s : Choice Y k d) (hk : 2≤k) (he : Even k)
    (hf : AntipodeFree Y) : Covered Y := by
  have hs : HalfSet Y k := ⟨he,hk,s.sub,s.size,hf⟩
  intro u hu
  have h : I*u∈roots (2*k) := by
    rw [mem_roots s.pos,mul_pow,(mem_roots s.pos).mp (s.sub hu),mul_one,pow_mul,
        I_sq,he.neg_one_pow]
  rcases hs.choice h with h' | h'
  · have := mul_mem_mul h' h'
    rwa [←pow_two (_*_ : ℂ),mul_pow,I_sq,neg_one_mul] at this
  have := mul_mem_mul h' h'
  rwa [←pow_two (-(_*_) : ℂ),neg_sq,mul_pow,I_sq,neg_one_mul] at this

theorem Packed.add (s : Packed S (shift b Y) h)
    (hk : 2≤k) (hb : b≠0) (hc : Choice Y k d)
    (he : Even k) (ho : Odd h) (hf : AntipodeFree Y) :
    General (insert 0 S) ∧ codes (insert 0 S)=codes S := by
  have ha : AntipodeFree (shift b Y) := scale_free hf hb
  have hw : Covered (shift b Y) := scale_covered (hc.covered hk he hf) b
  refine ⟨(general_figure ho s.unit ha).mono (insert_subset_insert 0 s.inside),?_⟩
  rw [codes_centre s.norm,union_eq_left,s.codes_eq]
  refine image_subset_iff.mpr fun x hx => ?_
  change x^2 ∈ Palette h _
  rw [mem_palette s.pos,ho.neg_pow,←pow_mul,mul_comm 2,pow_mul]
  exact hw _ ((mem_lift s.pos).mp (s.inside hx))

def maximumSize (v : ℂ) (k h : ℕ) :=
  k*h + if v^(2*k)=1 ∧ Even k ∧ Odd h then 1 else 0

theorem large.mono (hs : large m k) (hl : m≤n) : large n k :=
  ⟨hs.1.trans hl,hs.2.trans_le hl⟩

theorem full_budget (hh : 7≤h) (hk : 2≤k) (hl : k*h≤n) :
    (2*k-1)*h+7≤2*n := by
  rw [Nat.sub_mul,one_mul,mul_assoc]
  have := Nat.mul_le_mul_right h hk
  omega

theorem bound (hg : General P) (hh : 7≤h) (hk : 2≤k)
    (ha : ‖a‖=1) (hv : ‖v‖=1) (hd : Distinct v (2*k))
    (hs : codes P⊆Palette h (shift a (arc v (2*k-1))))
    (hn : large (k*h) (2*k-1)) : P.card≤maximumSize v k h := by
  by_cases hl : P.card≤k*h
  · exact hl.trans (Nat.le_add_right ..)
  have hn' := hn.mono (le_of_not_ge hl)
  have hw := full_budget hh hk (le_of_not_ge hl)
  by_cases hp : v^(2*k)=1
  · obtain ⟨hc,F,b,Y,hb,-,hy,hr,-⟩ := endpoint hg (by omega) hk ha hv hd hp hs hn' hw
    obtain ⟨he,ho,-⟩ := hr.centre hg hk (unit_ne hb) hy (hr.extra (by omega)).1
    rwa [maximumSize,ite_eq_left (And.intro hp (And.intro he ho))]
  exact (hl (recovery hg (by omega) hk ha hv (above hd hp) hs hn' hw).2.1).elim

theorem square_root (ha : ‖a‖=1) : ∃ b : ℂ, ‖b‖=1 ∧ b^2=a := by
  obtain ⟨b,hb⟩ := root_exists (by decide : 0<2) (unit_ne ha)
  exact ⟨b,(pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2≠0)).mp
    (by rw [←norm_pow,hb,ha,one_pow]),hb⟩

theorem attain (hh : 3≤h) (hk : 2≤k) (ha : ‖a‖=1) (hv : ‖v‖=1)
    (hd : Distinct v (2*k)) :
    ∃ P : Finset ℂ, General P ∧ P.card=maximumSize v k h ∧
      codes P=Palette h (shift a (arc v (2*k-1))) := by
  obtain ⟨b,hb,he⟩ := square_root ha
  have hu := unit_shift hb (arc_norm hv k)
  have hm : (shift b (arc v k)).card=k := by
    rw [shift_size (unit_ne hb),hd.card (unit_ne hv) (by omega)]
  have hp : 0<h := by omega
  unfold maximumSize
  split
  · next hs =>
    obtain ⟨ht,hk',ho⟩ := hs
    have hpr : IsPrimitiveRoot v (2*k) := IsPrimitiveRoot.mk_of_lt v (by omega) ht hd
    have hw := arc_pattern hpr hk hk'
    have hf : AntipodeFree (shift b (arc v k)) := scale_free hw.free (unit_ne hb)
    have hc : Covered (shift b (arc v k)) := scale_covered hw.covered b
    refine ⟨_,general_figure ho hu hf,by rw [card_figure hp hu,hm],?_⟩
    rw [codes_figure hh ho hu hc,shift_product,arc_products (by omega),he]
    rfl
  refine ⟨_,(hu.lifted hp).general,by rw [card_lift hp hu,hm,Nat.add_zero],?_⟩
  rw [chords_lift hh hu,shift_product,arc_products (by omega),he]
  rfl

/-- The same maximum applies with either containment or equality of directions. -/
theorem maximum (hh : 7≤h) (hk : 2≤k)
    (ha : ‖a‖=1) (hv : ‖v‖=1) (hd : Distinct v (2*k))
    (hn : large (k*h) (2*k-1)) :
    IsGreatest {n | ∃ P : Finset ℂ, General P ∧ P.card=n ∧
      codes P⊆Palette h (shift a (arc v (2*k-1)))} (maximumSize v k h) ∧
    IsGreatest {n | ∃ P : Finset ℂ, General P ∧ P.card=n ∧
      codes P=Palette h (shift a (arc v (2*k-1)))} (maximumSize v k h) := by
  obtain ⟨P,hg,he,hs⟩ := attain (by omega : 3≤h) hk ha hv hd
  refine ⟨⟨⟨P,hg,he,hs.subset⟩,?_⟩,⟨⟨P,hg,he,hs⟩,?_⟩⟩
  · rintro _ ⟨Q,hq,rfl,ht⟩
    exact bound hq hh hk ha hv hd ht hn
  rintro _ ⟨Q,hq,rfl,ht⟩
  exact bound hq hh hk ha hv hd ht.subset hn

end Bands
end Directions
