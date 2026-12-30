/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearOrder
/-!
# Sharp one-point deletion, affine extension and field rigidity
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

structure Puncture (P : Finset ℂ) (K : IntermediateField ℚ ℝ) (q t : ℕ) (z : ℂ) : Prop where
  over : Over K P
  repair : Repairs P z
  hull : Hull P (insert z P)
  peak : ∃ F, Peak (insert z P) K q t F

namespace Puncture

variable (h : Puncture P K q t z)
include h

theorem size : P.card+1=q*t := by
  obtain ⟨F,hF⟩ := h.peak
  rw [←hF.size,card_insert_of_notMem h.repair.1]

theorem count : (lines P).card+t=2*(q*t) := by
  obtain ⟨F,hF⟩ := h.peak
  rw [h.hull.same,hF.saving,hF.size]

theorem exact : (lines P).card=(2*q-1)*t := by
  have hc := h.count
  rw [Nat.sub_mul,one_mul,mul_assoc]
  omega

theorem unique (hw : w∉P) (hg : General (insert w P))
    (hm : (lines (insert w P)).card≤2*(q*t)-t) : w=z := by
  have hc := h.count
  exact (mem_insert.mp (h.hull.mem.mpr (show General (insert w P) ∧
    (lines (insert w P)).card≤(lines P).card from ⟨hg,by omega⟩))).resolve_right hw

theorem stack : ∃ T g, UnitStep K t g ∧ insert z P=chain T g t q := by
  obtain ⟨F,hF⟩ := h.peak
  exact hF.chain (h.hull.over h.over)

theorem extend (hn : 2≤P.card) (hp : ∀ x∈P, PointOver K x) :
    ∃ T g, UnitStep K t g ∧ insert z P=chain T g t q ∧ Realizes K T g t := by
  obtain ⟨F,hF⟩ := h.peak
  exact hF.extend (h.hull.coordinates hn hp)

theorem bounded [FiniteDimensional ℚ K] (hk : Module.finrank ℚ K≤d) (ht : t=cap d) :
    2*Module.finrank ℚ K=t.totient ∧
    (∀ w : ℂ, IsPrimitiveRoot w t → K=realCyclo w) ∧
      ∃ T g, Parameter t g ∧ insert z P=chain T g t q := by
  subst t
  obtain ⟨F,hF⟩ := h.peak
  have ha := hF.largest.admissible
  have he := cap_degree hk ha
  obtain ⟨T,g,hg,hT⟩ := h.stack
  exact ⟨he,fun _ hw => trace_degree_eq ha he hw,T,g,hg.parameter ha he,hT⟩

theorem integer (hn : 2≤P.card) (hp : IntegerPoints P) :
    IntegerPoints (insert z P) := by
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · obtain ⟨x,hx,y,hy,a,ha,rfl⟩ := h.repair.arithmetic hn
    obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := hp _ hx
    obtain ⟨⟨d,hd⟩,⟨e,he⟩⟩ := hp _ hy
    obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := hp _ ha
    exact ⟨⟨b+d-f,by simp [hb,hd,hf]⟩,⟨c+e-g,by simp [hc,he,hg]⟩⟩
  exact hp v hv

end Puncture

theorem Five.puncture (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t q, OrderBound K t → Even t →
      ∀ P : Finset ℂ, N≤P.card → P.card+1=q*t → General P → Over K P →
        2*(q*t)≤(lines P).card+t ∧
        ((lines P).card+t≤2*(q*t) ↔ ∃! z, Puncture P K q t z) := by
  obtain ⟨N,hN⟩ := h.one
  refine ⟨max N 5,?_⟩
  intro K t q ht he P hn hc hg hp
  by_cases hm : (lines P).card+t≤2*(q*t)
  · obtain ⟨z,F,hr,hh,hF⟩ := hN P hg (by omega) K t q hp ht he hc hm
    have hz : Puncture P K q t z := ⟨hp,hr,hh,F,hF⟩
    exact ⟨hz.count.ge,fun _ => ⟨z,hz,fun _ hw => hr.unique hw.repair hg (by omega) |>.symm⟩,fun _ => hm⟩
  exact ⟨by omega,fun ha => (hm ha).elim,fun ⟨_,hw,_⟩ => hw.count.le⟩

theorem Five.delete_one (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t q, OrderBound K t → Even t →
      ∀ Q : Finset ℂ, N<Q.card → Q.card=q*t → General Q → Over K Q →
        (lines Q).card+t≤2*(q*t) → ∀ z∈Q, Puncture (Q.erase z) K q t z := by
  obtain ⟨N,hN⟩ := h.puncture
  refine ⟨N,?_⟩
  intro K t q ht he Q hn hc hg hp hm z hz
  have hs := erase_subset z Q
  have hq : (Q.erase z).card+1=q*t := by rw [card_erase_of_mem hz];omega
  have hl : (lines (Q.erase z)).card≤(lines Q).card := by
    rw [card_lines,card_lines]
    exact card_le_card (codes_mono hs)
  obtain ⟨w,hw,-⟩ := (hN K t q ht he _ (by omega) hq (hg.mono hs)
    (hp.mono hs)).2.mp (by omega)
  have heq := hw.unique (notMem_erase _ _) (by rw [insert_erase hz];exact hg)
    (by rw [insert_erase hz];omega)
  subst w
  exact hw

theorem Five.one_hex (h : Five) :
    ∃ N, ∀ (P : Finset ℂ) q, N≤P.card → P.card+1=q*6 → General P →
      RationalFrame P → (lines P).card+4≤2*P.card →
        (lines P).card+4=2*P.card ∧
          ∃! z, Puncture P ⊥ q 6 z ∧
            (∃ T g, Parameter 6 g ∧ insert z P=chain T g 6 q) ∧
            (IntegerPoints P → IntegerPoints (insert z P)) := by
  obtain ⟨N,hN⟩ := h.puncture
  refine ⟨max N 2,?_⟩
  intro P q hn hc hg hp hm
  have hb : OrderBound ⊥ 6 := rational_period ▸ (largest_period ⊥).upper
  obtain ⟨hl,hh⟩ := hN _ _ _ hb (by decide) P (by omega) hc hg hp
  obtain ⟨z,hz,hu⟩ := hh.mp (by omega)
  exact ⟨by omega,z,⟨hz,(hz.bounded (d:=1)
    (by rw [IntermediateField.finrank_bot]) cap_one.symm).2.2,
    hz.integer (by omega)⟩,fun _ hv => hu _ hv.1⟩

end Directions.BandGap.Lift.Drop
