/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildLeaks

/-!
# Two triangles with a shared long side in the middle time interval
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v : ℤ → ℝ} {s : Scale} {t X U : Clock}
  {h b c a e i k : ℤ} {n : ℕ}

def RankedX (v : ℤ → ℝ) (X : Clock) : Prop :=
  ∀ ⦃p q⦄, v p < v q → ∀ᶠ n in atTop, X n q < X n p

structure Panel (d : Matrix) (v : ℤ → ℝ) (n : ℕ) (b c a e : ℤ) : Prop where
  ab : v a < v b
  bc : v b < v c
  ae : v a < v e
  ec : v e < v c
  init : d.rank (-(n:ℤ)) b < d.rank (-(n:ℤ)) c ∧
    d.rank (-(n:ℤ)) c < d.rank (-(n:ℤ)) a ∧ d.rank (-(n:ℤ)) a < d.rank (-(n:ℤ)) e
  stop : d.rank n a < d.rank n b ∧ d.rank n a < d.rank n c ∧ d.rank n e < d.rank n c

theorem AccurateHits.symm (hd : AccurateHits d v) (hi : v i ≠ v k) :
    d.hit i k = d.hit k i := by
  have hf : Flip (d.rank (d.hit i k)) (d.rank (d.hit i k+1)) i k :=
    (hd.order (by omega) hi).mpr ⟨le_rfl,by omega⟩
  have hh := (hd.order (by omega) hi.symm).mp hf.symm
  omega

theorem Panel.growth (hp : Panel d v n b c a e) (hd : AccurateHits d v)
    (hs : Covers s h n) (ho : ¬s.le (-(n:ℤ)-1) h)
    (hr : Reads s t) (he : Realizes d v t X U) (hx : RankedX v X) :
    ∀ᶠ m in atTop, X m a-X m c < 2 * (X m e-X m b) := by
  obtain ⟨hl,hm,hu⟩ := hp.init
  obtain ⟨hr₁,hr₂,hr₃⟩ := hp.stop
  have hf {i k} (hne : v i ≠ v k) := hd.order (l := -(n:ℤ)) (r := n) (by omega) hne
  have hab := (hf hp.ab.ne').mp (.inl ⟨hl.trans hm,hr₁⟩)
  have hac := (hf (hp.ab.trans hp.bc).ne).mp (.inr ⟨hm,hr₂⟩)
  have hce := (hf hp.ec.ne).mp (.inr ⟨hm.trans hu,hr₃⟩)
  have hca := (hf (hp.ab.trans hp.bc).ne').mp (.inl ⟨hm,hr₂⟩)
  have hbc := hd.past hl hp.bc
  have hae := hd.past hu hp.ae
  rw [hd.symm hp.ae.ne] at hae
  have hx₁ := he.lean (h := h) hr hp.ab.ne' (hp.ab.trans hp.bc).ne hp.bc.ne
    ((hx (hp.ab.trans hp.bc)).mono fun _ ht => ht.ne')
    ⟨fun k hl hr => hs k (by omega) (by omega),fun k hl hr => hs k (by omega) (by omega)⟩
    (fun ha => ho (ha.2 _ (by omega) (by omega)))
  have hx₂ := he.lean (h := h) hr hp.ec.ne (hp.ab.trans hp.bc).ne' hp.ae.ne'
    ((hx (hp.ab.trans hp.bc)).mono fun _ ht => ht.ne)
    ⟨fun k hl hr => hs k (by omega) (by omega),fun k hl hr => hs k (by omega) (by omega)⟩
    (fun ha => ho (ha.2 _ (by omega) (by omega)))
  filter_upwards [hx₁,hx₂,hx hp.bc,hx hp.ab,hx hp.ae] with m h₁ h₂ hb ha ha'
  rw [abs_of_pos (sub_pos.mpr hb),abs_of_pos (sub_pos.mpr (hb.trans ha))] at h₁
  rw [abs_of_neg (sub_neg.mpr ha'),abs_of_neg (sub_neg.mpr (hb.trans ha))] at h₂
  linarith

end Directions.BandGap.Lift.Rank.Wild
