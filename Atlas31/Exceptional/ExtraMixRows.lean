/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedStart
public import Atlas31.Assembly.AtlasClosed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Whole-turn equations for a completed symbolic table. -/

namespace Cert.Mixed.Extras

variable {m r : List ℕ} {w : Window} {f : Image} {R : Table}
  {t x y : ℝ} {z u v : ℂ} {i j a b : ℕ}

/-- The wrap-around labels in the final gap are differences. -/
def wheel (m : List ℕ) (f : Image) : List V :=
  (f 0 0 :: (List.range (m.length-1)).flatMap fun i =>
    f (i+1) 0 :: (List.range (n m i)).flatMap fun a =>
      (List.range (n m (i+1))).map fun b => f i a + f (i+1) b) ++
  (List.range (n m (m.length-1))).flatMap fun a =>
    (List.range (n m 0)).map fun b => f (m.length-1) a - f 0 b

theorem wheel_at (H : Atlas.Complete m w) (hf : Fits w t m f)
    (hz : z ∈ Atlas.circleLabels m w) : ∃ p ∈ wheel m f, p.At t z := by
  have h := H.many
  rcases List.mem_append.mp hz with he|he
  · rcases List.mem_cons.mp he with rfl|he
    · exact ⟨_,List.mem_append_left _ List.mem_cons_self,
        hf _ (by omega) _ (H.full.pos _ (by omega))⟩
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    have hi' := List.mem_range.mp hi
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨_,hi,List.mem_cons_self⟩)),
        hf _ (by omega) _ (H.full.pos _ (by omega))⟩
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hi,
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hb,rfl⟩⟩)⟩)),
      (hf _ (by omega) _ (List.mem_range.mp ha)).add
        (hf _ (by omega) _ (List.mem_range.mp hb))⟩
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,ha,List.mem_map.mpr ⟨_,hb,rfl⟩⟩),
    (hf _ (by omega) _ (List.mem_range.mp ha)).sub (hf _ (by omega) _ (List.mem_range.mp hb))⟩

def lastRows (m : List ℕ) (f : Image) :=
  let k := m.length-1
  (List.range (n m k - 1)).flatMap fun a =>
    (List.range (n m 0 - 1)).map fun b =>
      [V.cross (f k (a+1)-f 0 (b+1)) (f k a-f 0 b)]

def differences (m : List ℕ) (f : Image) :=
  let label := wheel m f
  (List.range m.length).flatMap fun j =>
    (List.range j).flatMap fun i =>
      (List.range (n m i)).flatMap fun a =>
        (List.range (n m j)).map fun b =>
          label.map fun u => V.cross (f i a - f j b) u

theorem last_hits (H : Atlas.Complete m w) (hf : Fits w t m f)
    {L : List Poly} (hL : L ∈ lastRows m f) : ∃ p ∈ L, p.At t 0 := by
  have h := H.many
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hL
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  have he := H.wrap a b (by omega) (by omega)
  refine ⟨_,List.mem_singleton_self _,?_⟩
  exact ((hf _ (by omega) _ (by omega)).sub (hf _ (by omega) _ (by omega))).detEq
    ((hf _ (by omega) _ (by omega)).sub (hf _ (by omega) _ (by omega))) he

theorem diff_hits (H : Atlas.Complete m w) (hf : Fits w t m f)
    {L : List Poly} (hL : L ∈ differences m f) : ∃ p ∈ L, p.At t 0 := by
  obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp hL
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  obtain ⟨z,hz,he⟩ := H.diff i a j b hi' hj' ha' hb'
  obtain ⟨v,hv,hh⟩ := wheel_at H hf hz
  exact ⟨_,List.mem_map.mpr ⟨_,hv,rfl⟩,
    ((hf i (by omega) a ha').sub (hf j hj' b hb')).detEq hh he⟩

/-- Added nonvanishing hypotheses will discard all listed roots simultaneously. -/
def closedProblem (m : List ℕ) (f : Image) (E : List Poly) : Problem :=
  ⟨positive m f, [Poly.X-1,Poly.X-2] ++ E, rows m f ++ lastRows m f ++ differences m f⟩

theorem closed_holds (H : Atlas.Complete m w) (hf : Fits w t m f)
    (h₁ : t ≠ 1) (h₂ : t ≠ 2) {E : List Poly} (he : ∀ p ∈ E, p.Ne t) :
    (closedProblem m f E).Holds t := by
  have h := holds H.window.toMixedFacts hf h₁ h₂
  refine ⟨h.pos,?_,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hh|hh
    · exact h.neq _ hh
    exact he _ hh
  intro L hL
  rcases List.mem_append.mp hL with hh|hh
  · rcases List.mem_append.mp hh with ha|ha
    · exact h.any _ ha
    exact last_hits H hf ha
  exact diff_hits H hf hh

end Cert.Mixed.Extras


end Directions.Critical
