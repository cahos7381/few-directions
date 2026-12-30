module

public import Lift30.Background.Rigidity.Escape28Speed
public import Directions.Margin.Sift27Book

/-!
# A fixed companion cannot follow a positive density of ranked pencils

If an edge x,y can be continued past y within its block, the continuation
z is no nearer horizontally to x. The five directions on x,u,y,z other
than x,u are then enough to use the marked-frame estimate.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {x y z : ℂ} {i j k K L r D : ℕ} {f : ℂ → ℂ}

def Around (r K i : ℕ) := i ≤ r+K ∧ r ≤ i+K

def pencil (P : Finset ℂ) (r K : ℕ) :=
  (Icc (r-K) (r+K)).image fun i => wrap (dir (slopeSet P) i)

def records (P : Finset ℂ) (K : ℕ) :=
  (range (slopeSet P).card).biUnion fun r => Sift.words (pencil P r K)

theorem record_count (hm : (lines P).card ≤ D*P.card) (K : ℕ) :
    (records P K).card ≤ (D*(2*K+1)^5)*P.card := by
  unfold records
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ ((2*K+1)^5) _).trans
  · rw [smul_eq_mul,card_range]
    rw [card_lines] at hm
    exact (Nat.mul_le_mul_right _ (card_image_le.trans hm)).trans_eq (by ring)
  intro r _
  rw [Sift.words_card]
  apply Nat.pow_le_pow_left
  unfold pencil
  apply card_image_le.trans
  rw [Nat.card_Icc]
  omega

theorem pencil_mem (hp : Wiring.Regular P) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y)
    (h : Around r K (tick P x y)) : code (y-x) ∈ pencil P r K := by
  have he : Wiring.Edge P (tick P x y) x y := ⟨hx,hy,hne,rfl⟩
  unfold Around at h
  refine mem_image.mpr ⟨tick P x y,mem_Icc.mpr ⟨by omega,h.1⟩,?_⟩
  rw [tick,dir_rank he.mem,hp.fan_edge he]

structure Shadow (P : Finset ℂ) (L K : ℕ) (f : ℂ → ℂ) (x y : ℂ) : Prop where
  mem : f x ∈ P
  move : x ≠ f x
  follows : ∀ z ∈ P, |y.re-x.re| ≤ |z.re-x.re| → Around (tick P x y) L (tick P x z) →
    f x ≠ z ∧ Around (tick P x y) K (tick P (f x) z)

theorem Shadow.capture (h : Shadow P L K f x y) (hp : Wiring.Regular P)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hu : |y.re-x.re| ≤ |z.re-x.re|)
    (ha : Around (tick P x y) L (tick P x z)) (hb : Around (tick P x y) L (tick P y z)) :
    (x,y) ∈ Sift.frames P (records P (K+L)) f := by
  obtain ⟨hf,hf'⟩ := h.follows y hy le_rfl ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  obtain ⟨hg,hg'⟩ := h.follows z hz hu ha
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,z,⟨hx,h.mem,hy,hz,h.move,hxy,hxz,hf,hg,hyz⟩,?_⟩
  refine mem_biUnion.mpr ⟨tick P x y,mem_range.mpr (hp.tick_lt hx hy hxy),?_⟩
  change Sift.word x (f x) y z ∈ Sift.words (pencil P (tick P x y) (K+L))
  unfold Around at ha hb hf' hg'
  exact mem_product.mpr ⟨pencil_mem hp hx hz hxz (by unfold Around; omega),mem_product.mpr
    ⟨pencil_mem hp hx hy hxy (by unfold Around; omega),mem_product.mpr
    ⟨pencil_mem hp hy hz hyz (by unfold Around; omega),mem_product.mpr
    ⟨pencil_mem hp h.mem hz hg (by unfold Around; omega),
      pencil_mem hp h.mem hy hf (by unfold Around; omega)⟩⟩⟩⟩

theorem cross_trans (hp : Wiring.Regular P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hij : i ≤ j) (h : meeting P i j x y) (h' : meeting P i j y z) :
    meeting P i j x z := by
  obtain ⟨ha,hb⟩ := (meeting_iff hp hx hy hij).mp h
  obtain ⟨hc,hd⟩ := (meeting_iff hp hy hz hij).mp h'
  exact (meeting_iff hp hx hz hij).mpr ⟨ha.trans hc,hd.trans hb⟩

theorem Shadow.right (h : Shadow P L K f x y) (hp : Wiring.Regular P)
    (hx : x ∈ P) (hy : y ∈ P) (hm : meeting P i (i+L) x y)
    (hne : (x,y) ∉ Sift.frames P (records P (K+L)) f) : y ∈ teamL P i (i+L) := by
  refine mem_filter.mpr ⟨hy,?_⟩
  rintro ⟨z,hz,hz'⟩
  have hc := cross_trans hp hx hy hz (Nat.le_add_right _ _) hm hz'
  apply hne (h.capture hp hx hy hz (ne_of_apply_ne _ hm.1.ne) (ne_of_apply_ne _ hz'.1.ne)
    (ne_of_apply_ne _ hc.1.ne) _ _ _)
  · rw [abs_of_pos (sub_pos.mpr hm.1),abs_of_pos (sub_pos.mpr hc.1)]
    exact sub_le_sub_right hz'.1.le _
  all_goals unfold Around; unfold meeting at *; omega

theorem Shadow.left (h : Shadow P L K f y x) (hp : Wiring.Regular P)
    (hx : x ∈ P) (hy : y ∈ P) (hm : meeting P i (i+L) x y)
    (hne : (y,x) ∉ Sift.frames P (records P (K+L)) f) : x ∈ teamR P i (i+L) := by
  refine mem_filter.mpr ⟨hx,?_⟩
  rintro ⟨z,hz,hz'⟩
  have hc := cross_trans hp hz hx hy (Nat.le_add_right _ _) hz' hm
  apply hne (h.capture hp hy hx hz (ne_of_apply_ne _ hm.1.ne') (ne_of_apply_ne _ hz'.1.ne')
    (ne_of_apply_ne _ hc.1.ne') _ _ _)
  · rw [abs_of_neg (sub_neg.mpr hm.1),abs_of_neg (sub_neg.mpr hc.1)]
    linarith only [hz'.1]
  all_goals
    rw [tick_symm P y x]
    first | rw [tick_symm P y z] | rw [tick_symm P x z]
    unfold Around
    unfold meeting at *
    omega

end Directions.BandGap.Escape28.Clock
