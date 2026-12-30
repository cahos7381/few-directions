module

public import Lift30.Background.Structure.BorderFullAdjacent

/-!
# Full polygon and two vacancies force two ordinary intervals
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


def block (g : ℂ) (p q a : ℕ) := twinSet g (g^(p+a)) p q

theorem mem_block {a : ℕ} :
    x∈block g p q a ↔ (∃ i<p, g^i=x) ∨ (∃ j<q, g^(p+a+j)=x) := by
  simp only [block,mem_twinSet,pow_add,mul_assoc]

theorem rows_forced (hN : 3≤N) (hu : A⊆roots N) (ha : A.card=p+q) (hp : 0<p) (hq : 0<q)
    (hr : A=twinSet g c p q) (hg : IsPrimitiveRoot g N) :
    ∃ a : ℕ, p+q+a≤N ∧ A=block g p q a := by
  have hn : 0<N := by omega
  have hv := card_le_card hu
  rw [card_roots hn] at hv
  have ht : c∈A := by rw [hr];exact mem_twinSet.mpr (.inr ⟨0,hq,by simp⟩)
  have hz := hg.ne_zero hn.ne'
  have he : c≠0 := unit_ne (roots_unit hn (hu ht))
  have hd := large_step hg le_rfl
  have hs : Disjoint (arc g p) (tile g c q) := by
    have hh := card_union_add_card_inter (arc g p) (tile g c q)
    have hev : (arc g p ∪ tile g c q).card=p+q := by rw [hr] at ha;exact ha
    rw [hev,hd.card hz (by omega),tile_size hd hz he (by omega)] at hh
    rw [disjoint_iff_inter_eq_empty,←card_eq_zero]
    omega
  have : NeZero N := ⟨hn.ne'⟩
  obtain ⟨d,hd',hdc⟩ := hg.eq_pow_of_pow_eq_one ((mem_roots hn).mp (hu ht))
  have h₁ : p≤d := by
    by_contra! hh
    exact disjoint_left.mp hs (mem_arc.mpr ⟨d,hh,hdc⟩) (mem_tile.mpr ⟨0,hq,by simp⟩)
  have h₂ : d+q≤N := by
    by_contra! hh
    apply disjoint_left.mp hs (mem_arc.mpr ⟨0,hp,pow_zero _⟩)
    exact mem_tile.mpr ⟨N-d,by omega,by rw [←hdc,←pow_add,Nat.add_sub_of_le hd'.le,hg.pow_eq_one]⟩
  exact ⟨d-p,by omega,by rw [hr,block,Nat.add_sub_of_le h₁,hdc]⟩

theorem rail_block (o : Rail P i M F) (hw : Alternating (F ∘ M) P.card s t)
    (hs : s≠0) (ht : t≠0) (hn : P.card=p+q) (hr : q≤p) (hl : p≤q+1)
    (hN : 3≤N) (hu : P.image F⊆roots N)
    (hg : IsPrimitiveRoot (t/s) N) :
    ∃ a : ℕ, p+q+a≤N ∧ P.image F=block (t/s) p q a := by
  have h := o.big
  exact rows_forced hN hu (by rw [card_image_of_injective _ F.injective,hn]) (by omega)
    (by omega) (o.split hw hs ht hn hr hl) hg

theorem extract_block (hP : Regular P) (hn : 5≤P.card)
    (hm : (lines P).card=N) (hN : 3≤N) (hv : vacancies P i=2) (hf : FitsOrder P N) :
    ∃ (F : PlaneMap) (g : ℂ) (a : ℕ), (g=base N ∨ g=(base N)⁻¹) ∧ P.card+a≤N ∧
      P.image F=block g ((P.card+1)/2) (P.card/2) a := by
  have hp : 0<N := by omega
  obtain ⟨M,F,o⟩ := rail hP (hf.ellipse hp) hn hv
  have h₁ : 1∈P.image F := mem_image.mpr ⟨_,o.mem 0 (by omega),o.start⟩
  have hu := hf.normal hp hn o.image_unit h₁
  have he : products (P.image F)=roots N := by
    apply eq_of_subset_of_card_le (Rim.product_in hp hu)
    rw [prod_card,card_codes_affine,←card_lines,hm,card_roots hp]
  unfold vacancies at hv
  obtain ⟨a,ha⟩ := exists_at (P:=P) (i:=i) (by omega)
  obtain ⟨b,hb⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  have hs := at_label hP o.image_unit ha
  have ht := at_label hP o.image_unit hb
  have h : Near (products (P.image F)) (label F a) (label F b) :=
    ⟨fun h => (ha.less hb (by omega)).ne (label_inj F (Units.ext h)),face_label hP F ha hb⟩
  have h' := h.reverse (prod_unit o.image_unit) hs ht
  rw [he] at hs ht h h'
  have hg (g : ℂ) (hh : g=base N ∨ g=(base N)⁻¹) : IsPrimitiveRoot g N := by
    rcases hh with rfl|rfl
    · exact base_prim hp
    exact (base_prim hp).inv
  rcases o.alternating ha hb with hw|hw
  · have hh := consecutive_root hN hs ht h
    obtain ⟨r,hr,hr'⟩ := rail_block (p:=(P.card+1)/2) (q:=P.card/2) o hw
      (label F a).ne_zero (label F b).ne_zero (by omega) (by omega) (by omega) hN hu (hg _ hh)
    exact ⟨F,_,r,hh,by omega,hr'⟩
  have hh := consecutive_root hN ht hs h'
  obtain ⟨r,hr,hr'⟩ := rail_block (p:=(P.card+1)/2) (q:=P.card/2) o hw
    (label F b).ne_zero (label F a).ne_zero (by omega) (by omega) (by omega) hN hu (hg _ hh)
  exact ⟨F,_,r,hh,by omega,hr'⟩

end Turn.Margin

end Directions
