/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudPoints

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

theorem confined (F : Packet D) : Empirical.Confined F.law := by
  intro ε hε
  obtain ⟨H,hH,hh⟩ := F.tight ε hε
  let M := max 20 H
  have hm : 20 ≤ M := le_max_left ..
  have hm' : H ≤ M := le_max_right ..
  refine ⟨Metric.closedBall 0 M,isCompact_closedBall ..,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨E,hE,he⟩ := hn
  let T := E.image Subtype.val
  have ht : (T.card:ℝ) ≤ ε*(F.horizon n).card := by
    have h₁ : (T.card:ℝ) ≤ E.card := by exact_mod_cast (card_image_le (s:=E) (f:=Subtype.val))
    exact h₁.trans (hE.trans (mul_le_mul_of_nonneg_left (F.horizon_scale n).1 hε.le))
  apply Empirical.card_up Metric.isClosed_closedBall.measurableSet hε.le ht
  intro i _ hi
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases hz : F.site n i = far
  · rw [hz]
    simpa [far,Prod.norm_mk] using hm
  obtain ⟨p,rfl,hp,he'⟩ := site_ne hz
  have hp' : p ∉ E := fun he => hi (mem_image_of_mem _ he)
  obtain ⟨ha,hu⟩ := he p (by unfold screened at hp;linarith [F.size_pos n]) hp'
  rw [he']
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  exact ⟨(screened_iff.mp hp).trans (by linarith), (bounded _).trans (hH.trans hm'),
    ha.trans hm',hu.trans hm'⟩

theorem along_limit (F : Packet D) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (π : ProbabilityMeasure MacroPoint),
      (F.sub hφ.tendsto_atTop).AlongLimit π := by
  obtain ⟨φ,π,hφ,hπ⟩ := F.confined.extract
  exact ⟨φ,hφ,π,hπ⟩

def speeds (x : State B) (L : ℝ) := closure (Set.range (along x L))

theorem speed_bound {v : ℝ} (h : v ∈ speeds x L) : |v| ≤ 1 := by
  apply closure_minimal (t:={v : ℝ | |v| ≤ 1}) _ (isClosed_le continuous_abs continuous_const) h
  rintro _ ⟨i,rfl⟩
  exact bounded i

theorem speed_compact (x : State B) (L : ℝ) : IsCompact (speeds x L) :=
  (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).of_isClosed_subset isClosed_closure
    (fun _ hv => abs_le.mp (speed_bound hv))

theorem AlongLimit.supported (h : F.AlongLimit π) {z : MacroPoint}
    (hz : z ∈ (π:Measure MacroPoint).support) :
    z = far ∨ z.2.1 ∈ speeds x L ∧ |z.1| ≤ 12 := by
  let S : Set MacroPoint := {z | z = far ∨ z.2.1 ∈ speeds x L ∧ |z.1| ≤ 12}
  have hs : IsClosed S := isClosed_singleton.union
    ((isClosed_closure.preimage (continuous_fst.comp continuous_snd)).inter
      (isClosed_le continuous_fst.abs continuous_const))
  have ht : ∀ n i, F.site n i ∈ S := by
    intro n i
    by_cases he : F.site n i = far
    · exact .inl he
    obtain ⟨p,_,hp,hp'⟩ := site_ne he
    rw [hp']
    exact .inr ⟨subset_closure (Set.mem_range_self _),screened_iff.mp hp⟩
  by_contra hn
  obtain ⟨δ,hδ,hh⟩ := Empirical.below h hs.isOpen_compl
    ((Measure.mem_support_iff_forall _).mp hz _ (hs.isOpen_compl.mem_nhds hn))
  obtain ⟨n,hn⟩ := hh.exists
  have he := Empirical.card_up hs.measurableSet (s:=F.horizon n)
    (hs:=F.horizon_nonempty n) (v:=F.site n) (E:=∅) (ε:=0) le_rfl (by simp)
    (fun i _ _ => ht n i)
  exact hn.not_ge (he.trans hδ.le)

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
