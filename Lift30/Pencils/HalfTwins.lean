/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfCore

/-!
# Extra directions from a centre or the second member of a pole pair
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open LinearBound Trim Chord

variable {D h : ℕ} {P A I Z : Finset ℂ} {p : ℂ}

namespace Circular

theorem representatives (c : Circular P A D) :
    ∃ I ⊆ (P\A).erase 0, Set.InjOn symmetry ↑I ∧ I.card=D ∧
      (∀ x∈(P\A).erase 0, x∈I ∨ -x∈I) := by
  obtain ⟨I,hi,hj,hc⟩ := LinearBound.representatives _ c.count.ge
  have he : I.image symmetry = ((P\A).erase 0).image symmetry :=
    eq_of_subset_of_card_le (image_mono _ hi) (by rw [card_image_of_injOn hj,c.count,hc])
  refine ⟨I,hi,hj,hc,?_⟩
  intro x hx
  have hx' := mem_image_of_mem symmetry hx
  rw [←he] at hx'
  obtain ⟨y,hy,he⟩ := mem_image.mp hx'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl|he
  · exact Or.inl hy
  exact Or.inr (he ▸ hy)

theorem target_seen (c : Circular P A D) (hp : p ∈ (P\A).erase 0) :
    (targets P A p).image (fan p) ⊆ codes P := by
  have hp' := (mem_sdiff.mp (mem_erase.mp hp).2).1
  have ho : ‖p‖≠1 := c.core.offCurve _ (mem_erase.mp hp).2
  apply image_subset_iff.mpr
  intro x hx
  unfold targets at hx
  split at hx
  · rename_i hn
    have he := mem_both.mp hx
    have hu : ‖x‖=1 :=
      he.elim (c.core.onCurve x) (fun h => by rw [←norm_neg];exact c.core.onCurve _ h)
    exact Hidden.cover_fan hp' hn ho hu (he.imp (c.core.sub ·) (c.core.sub ·))
  exact code_sub_mem (c.core.sub hx) hp' (fun h => ho (h ▸ c.core.onCurve x hx))

theorem shared_base (c : Circular P A D) (hh : 0<h)
    (hi : I⊆(P\A).erase 0) (hj : Set.InjOn symmetry ↑I)
    (hs : ∀ p∈I, targets P A p ⊆ roots (2*h)) (hc : I.card=D)
    (hz : Z ⊆ roots (2*h)) (hu : Z ⊆ codes P) :
    Z.card + D*A.card + (twins P I).card * imbalance A + 14*D ≤
      (codes P).card + 28*D^2 := by
  let F (p : ℂ) := (targets P A p).image (fan p) \ layer (2*h) (-1)
  have hn : 0<2*h := by omega
  have hp (p) (hp : p∈I) : p≠0 ∧ ‖p‖≠1 :=
    ⟨(mem_erase.mp (hi hp)).1,c.core.offCurve _ (mem_erase.mp (hi hp)).2⟩
  have h₁ (p) (h' : p∈I) : (targets P A p).card ≤ (F p).card + 14 := by
    have ha : ∀ x∈targets P A p, ‖x‖=1 := fun _ hx => roots_unit hn (hs p h' hx)
    have he (z) (hz : z∈codes (targets P A p)) : z∈layer (2*h) (-1) := by
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hz
      rw [code_chord (ha x hx) (ha y hy) hxy]
      exact mem_image.mpr ⟨_,mul_mem_roots hn (hs p h' hx) (hs p h' hy),neg_one_mul _⟩
    have ht := cost hn (hp p h').1 (hp p h').2 ha (U:={1}) (V:={1})
      (fun _ hx => mem_singleton.mpr ((mem_roots hn).mp (hs p h' hx)))
      (fun z hz => by
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        rw [neg_one_mul,neg_neg,mem_singleton];exact (mem_roots hn).mp hy)
      (fun _ hx _ hy _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm) he
    rw [card_singleton] at ht
    exact ht
  have h₂ (p) (hp' : p∈I) (q) (hq' : q∈I) (he : p≠q) :
      (F p ∩ F q).card ≤ 2*28 := by
    refine (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans ?_
    exact direction_fan_finite hn (hs p hp') (hs q hq')
      (hp p hp').1 (hp p hp').2 (hp q hq').1 (hp q hq').2
      (fun e => he (hj hp' hq' e))
  have h₃ (p) (_ : p∈I) : Disjoint (F p) Z := by
    refine disjoint_left.mpr ?_
    intro z hx h
    apply (mem_sdiff.mp hx).2
    rw [mem_layer hn (by norm_num),(even_two_mul _).neg_one_pow]
    exact (mem_roots hn).mp (hz h)
  have hf : Z ∪ I.biUnion F ⊆ codes P := by
    refine union_subset hu ?_
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact c.target_seen (hi hp) (mem_sdiff.mp hx).1
  have ht := accumulate F (fun p => (targets P A p).card) h₁ h₂ h₃
  rw [targets_sum,hc] at ht
  linarith only [ht,card_le_card hf]

theorem even (c : Circular P A D) (hh : 0<h) (ha : OneLayer A h)
    (hn : 9000000*(8*D)^7 ≤ P.card) (hd : 1≤D)
    (hm : 2*(codes P).card ≤ (2*D+3)*P.card) (he : A.card+D+1 ≤ P.card) : Even h := by
  obtain ⟨I,hi,hj,hc,ht⟩ := c.representatives
  have hs (p) (_ : p∈I) := targets_double P p hh ha.sub
  have hz : codes A ⊆ roots (2*h) := by
    rw [ha.dirs,←neg_roots]
    exact image_subset_iff.mpr (fun _ hx => Moving.neg_root (by omega)
      (even_two_mul _) (twice_root hh hx))
  have hp := c.size
  have hg : 2*A.card+D*A.card+14*D > (codes P).card+28*D^2 := by
    have h₁ := Nat.pow_le_pow_right (show 0<8*D by omega) (by decide : 2≤7)
    have h₂ := Nat.mul_le_mul hd hd
    have h₃ := Nat.le_self_pow (by decide : (2:ℕ)≠0) D
    linarith only [hn,h₁,h₂,h₃,hm,Nat.mul_le_mul_left (2*D+4) hp]
  by_contra ho
  have ho' := Nat.not_even_iff_odd.mp ho
  have hfree : AntipodeFree A := by
    intro x hx hn
    have he := (mem_roots hh).mp (ha.sub hn)
    rw [ho'.neg_pow,(mem_roots hh).mp (ha.sub hx)] at he
    norm_num at he
  by_cases h0 : 0∈P
  · have hz' : codes (insert 0 A) ⊆ roots (2*h) := by
      rw [codes_centre c.core.onCurve]
      exact union_subset hz (fun _ hx => twice_root hh (squares_subset_roots hh ha.sub hx))
    have hl := c.shared_base hh hi hj hs hc hz' (codes_mono (insert_subset h0 c.core.sub))
    have := ha.large hh hfree c.core.onCurve
    omega
  have hu : 1≤(twins P I).card := by
    by_contra! hn'
    have hx : P\A ⊆ I := by
      intro x hx
      have hx' : x∈(P\A).erase 0 := mem_erase.mpr ⟨fun e => h0 (e ▸ (mem_sdiff.mp hx).1),hx⟩
      rcases ht x hx' with h|h
      · exact h
      have he : -x∈twins P I := mem_filter.mpr ⟨h,by rw [neg_neg];exact (mem_sdiff.mp hx).1⟩
      have := card_pos.mpr (show (twins P I).Nonempty from ⟨_,he⟩)
      omega
    have := card_sdiff_add_card_eq_card c.core.sub
    have := card_le_card hx
    omega
  have hd : Disjoint A (negs A) := disjoint_left.mpr fun x hx hy => hfree x hx (mem_negs.mp hy)
  have hq : imbalance A = A.card := by
    rw [imbalance,both,card_union_of_disjoint hd,negs_size];omega
  have hl := c.shared_base hh hi hj hs hc hz (codes_mono c.core.sub)
  rw [ha.card hh,hq] at hl
  have := ha.size hh
  have := Nat.mul_le_mul_right A.card hu
  omega

end Circular
end HalfFan

end Directions.BandGap.Lift

