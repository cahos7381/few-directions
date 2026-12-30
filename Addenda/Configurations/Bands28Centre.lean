module

public import Addenda.Configurations.Bands28Endpoint

/-!
# Which reflected choices allow one more point?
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

theorem Packed.free (s : Packed S X h) (ha : AntipodeFree S) :
    AntipodeFree X := by
  have hu : UnitSet (X.image (·^2)) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    rw [norm_pow,s.unit _ hp,one_pow]
  have hi : S.image (·^2) ⊆ Phase.lift h (X.image (·^2)) := by
    apply image_subset_iff.mpr
    intro y hy
    rw [mem_lift s.pos,←pow_mul,mul_comm 2,pow_mul]
    exact mem_image_of_mem _ ((mem_lift s.pos).mp (s.inside hy))
  have hl := card_le_card hi
  rw [ha.squares_card (Subset.refl _), card_lift s.pos hu] at hl
  have he : (X.image (·^2)).card=X.card := by
    refine le_antisymm card_image_le (le_of_not_gt ?_)
    intro hc
    have ht := Nat.mul_le_mul_right h (show (X.image (·^2)).card+1≤X.card from hc)
    rw [Nat.succ_mul] at ht
    have := s.budget
    omega
  intro z hz hn
  exact unit_ne (s.unit _ hz) (neg_eq_self.mp ((card_image_iff.mp he) hn hz (neg_sq _)))

theorem Reading.free (s : Reading P h k F (shift b Y))
    (hg : General P) (hz : 0∈P.image F) : AntipodeFree Y := by
  have ha := s.sample.free (General.antipodeFree
    (by rw [insert_erase hz];exact hg.image_affine F) s.sample.norm)
  intro z hz hn
  exact ha _ (mem_shift.mpr ⟨_,hz,rfl⟩) (mem_shift.mpr ⟨_,hn,mul_neg ..⟩)

theorem Reading.covered (s : Reading P h k F (shift b Y))
    (hg : General P) (hk : 2≤k) (hb : b≠0) (hz : 0∈P.image F) : Covered Y := by
  intro y hy
  have h := s.rays hg (by omega) hz _ (mem_shift.mpr ⟨y,hy,rfl⟩)
  rw [shift_product,mul_pow,←mul_neg] at h
  obtain ⟨p,hp,he⟩ := mem_shift.mp h
  exact mul_left_cancel₀ (pow_ne_zero 2 hb) he ▸ hp

theorem Choice.even (s : Choice Y k d) (hf : AntipodeFree Y) (hc : Covered Y) :
    Even k := by
  have hl : Y*Y⊆(roots (2*k)).erase d := by
    intro z hz
    refine mem_erase.mpr ⟨fun h => s.avoids (h ▸ hz),?_⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp hz
    exact mul_mem_roots s.pos (s.sub hp) (s.sub hq)
  have ht := card_le_card hl
  rw [card_erase_of_mem s.omitted,card_roots s.pos] at ht
  have hp := s.positive
  obtain ⟨x,hx,hi⟩ := Phase.first hf hc (by rw [s.size];omega)
  have he := (mem_roots s.pos).mp (s.sub hi)
  rw [mul_pow,(mem_roots s.pos).mp (s.sub hx),mul_one,pow_mul,I_sq] at he
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_pow,one_pow] at he
  norm_num at he

theorem Reading.centre (s : Reading P h k F (shift b Y))
    (hg : General P) (hk : 2≤k) (hb : b≠0) (hc : Choice Y k d)
    (hz : 0∈P.image F) : Even k ∧ Odd h ∧ AntipodeFree Y :=
  ⟨hc.even (s.free hg hz) (s.covered hg hk hb hz),s.odd hg (by omega) hz,s.free hg hz⟩

theorem Reading.full (s : Reading P h k F X) (hn : P.card=k*h)
    (hz : 0∉P.image F) : P.image F=Phase.lift h X := by
  have hs := s.sample.inside
  rw [erase_eq_of_notMem hz] at hs
  exact eq_of_subset_of_card_le hs (by
    rw [card_lift s.sample.pos s.sample.unit,s.size,card_image_of_injective _ F.injective,hn])

theorem Reading.extra (s : Reading P h k F X) (hn : k*h<P.card) :
    0∈P.image F ∧ P.image F=Phase.figure h X := by
  have hu := s.sample.size
  rw [s.size] at hu
  have hh : (P.image F).card=P.card := card_image_of_injective _ F.injective
  have hz : 0∈P.image F := by
    by_contra hw
    rw [erase_eq_of_notMem hw,hh] at hu
    omega
  have he := eq_of_subset_of_card_le s.sample.inside (by
    rw [card_erase_of_mem hz,hh,card_lift s.sample.pos s.sample.unit,s.size];omega)
  exact ⟨hz,by rw [figure,←he,insert_erase hz]⟩

end Bands
end Directions
