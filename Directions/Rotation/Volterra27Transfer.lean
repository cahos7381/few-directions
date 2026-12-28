module

public import Directions.Rotation.Volterra27Cross

/-!
# Clipping transfers every tail test to the scalar inequality
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {f g : ℝ → ℝ} {m t : ℝ} {α p n : Measure ℝ}

theorem Shape.outer_saving (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    [IsFiniteMeasure p] [IsFiniteMeasure n]
    (hp : p ≤ posTail f m) (hn : n ≤ negTail g m) (ht : mass (p+n) = m-t) :
    ∃ x ∈ Icc (0:ℝ) m, ∃ y ∈ Icc (0:ℝ) m, x+y = 2*(m-t) ∧ |x-y| ≤ 1-m ∧
      saving (p+n) (middle f g m) ≤ benefit f g m x y := by
  have hp' : 2*mass p ∈ Icc (0:ℝ) m := by
    have hle : mass p ≤ mass (posTail f m) :=
      ENNReal.toReal_mono (measure_lt_top _ _).ne (hp _)
    rw [pos_mass h.mono hm.1] at hle
    exact ⟨by linarith only [mass_pos p],by linarith only [hle]⟩
  have hn' : 2*mass n ∈ Icc (0:ℝ) m := by
    have hle : mass n ≤ mass (negTail g m) :=
      ENNReal.toReal_mono (measure_lt_top _ _).ne (hn _)
    rw [neg_mass h.mono' hm.1] at hle
    exact ⟨by linarith only [mass_pos n],by linarith only [hle]⟩
  obtain ⟨x,hx,y,hy,he,hd,hx',hy'⟩ := clip_lengths hp' hn' hm.2
  have hc := h.clipping hm hp hn hx hy he hd hx' hy'
  rw [mass_add] at ht
  refine ⟨x,hx,y,hy,by linarith only [ht,he],hd,?_⟩
  rw [← h.saving_eq hm hx hy]
  exact hc.saving_le (within_of_le (h.pos_box hm) hp) (within_of_le (h.neg_box hm) hn)
    (h.pos_box ⟨hx.1,hx.2.trans hm.2⟩) (h.neg_box ⟨hy.1,hy.2.trans hm.2⟩) (h.middle_box hm)

theorem Shape.pass_subtract (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    (ht : PassAt 1 (slice f g) (posTail f m) (negTail g m) t) :
    ∃ p n : Measure ℝ, IsFiniteMeasure p ∧ IsFiniteMeasure n ∧
      p ≤ posTail f m ∧ n ≤ negTail g m ∧ mass (p+n) = m-t ∧
      benefit f g m m m - saving (p+n) (middle f g m) ≤
        t + m/2 * total (average f g) m - moment (average f g) m := by
  obtain ⟨α,hα,ht,he⟩ := ht
  have : IsFiniteMeasure α := isFiniteMeasure_of_le _ hα
  obtain ⟨u,v,p,n,iu,iv,ip,inn,hu,hv,h₁,h₂⟩ := split_submeasure hα
  have hp : p ≤ posTail f m := hu.symm ▸ Measure.le_add_left le_rfl
  have hn : n ≤ negTail g m := hv.symm ▸ Measure.le_add_left le_rfl
  have hsum : posTail f m + negTail g m = α + (p+n) := by
    rw [hu,hv,h₁,add_add_add_comm]
  have hb := bounded_sum (h.pos_box hm) (h.neg_box hm)
  rw [hsum] at hb
  refine ⟨p,n,ip,inn,hp,hn,?_,?_⟩
  · have hh := congrArg mass hsum
    rw [mass_add,mass_add,ht,pos_mass h.mono hm.1,neg_mass h.mono' hm.1] at hh
    linarith only [hh]
  have hfull : m ∈ Icc (0:ℝ) m := ⟨hm.1,le_rfl⟩
  rw [h.decompose hm,h₂,h.same_energy hm,hsum,
    charge_identity (within_sum.mp hb).1 (within_sum.mp hb).2 (h.middle_box hm)] at he
  rw [← h.saving_eq hm hfull hfull,hsum]
  linarith only [he]

theorem Shape.scalar_test (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    (ht : PassAt 1 (slice f g) (posTail f m) (negTail g m) t) :
    TailBound (average f g) m t := by
  obtain ⟨p,n,ip,inn,hp,hn,he,hc⟩ := h.pass_subtract hm ht
  obtain ⟨x,hx,y,hy,hxy,hd,hs⟩ := h.outer_saving hm hp hn he
  apply tail_of_benefit h.mono h.mono' h.cap h.cap' hm.1 hx hy hd hxy
  exact (sub_le_sub_left hs _).trans hc

end Directions.Volterra
