/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.MiniCertRow0
public import Atlas31.Singleton.MiniCertRow1
public import Atlas31.Singleton.MiniCertRow2
public import Atlas31.Singleton.MiniCertRow3
public import Atlas31.Singleton.MiniCertRow4
public import Atlas31.Singleton.MiniCertRow5
public import Atlas31.Singleton.MiniCertRat
public import Atlas31.Singleton.MiniCertStart

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Short complete singleton windows from the six possible initial pairs. -/

namespace Cert.Single.Mini

open IndexedSpokes
variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ}

local macro "solve_entry" : tactic =>
  `(tactic| (norm_num [plug] <;> first | positivity | (constructor <;> linarith) | linarith | (field_simp <;> ring)))

theorem row0 (H : C.SingleMini l w) (ht : 0 < t) (h : C.BA l (1+t) 2) :
    Atlas.Listed Atlas.singles (miniShape C.s w) := by
  have he : ∀ k ∈ ([] : List ℤ), t ≠ (k:ℝ) := by
    simp
  have hb : Scenario Row0.mode [] C l w t :=
    ⟨H,ht,he,by change false = true → C.AllA; simp,neBA H h (by positivity)⟩
  obtain ⟨h2,h3⟩ := initial H h.1 h.2
  rw [h2] at h3
  refine Branch0.n4_0 hb ?_ H.low
  refine first_pair H (z:=⟨[-1],[0,1],[1,1]⟩) (u:=⟨[-2],[-1,1],[1,1]⟩) ?_ ?_
  · apply pair2 h2 <;> solve_entry
  apply pair3 h3 <;> solve_entry

theorem row1 (H : C.SingleMini l w) (ht : 0 < t) (h : C.BA l (1+t) (1+t)) :
    Atlas.Listed Atlas.singles (miniShape C.s w) := by
  by_cases ex3 : t=3
  · subst t
    exact RatWindow.Mini.by_tree H (aa:=false) (by simp) h.1 h.2
      RatWindow.Mini.plan13_checked (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num)
  by_cases ex2 : t=2
  · subst t
    exact RatWindow.Mini.by_tree H (aa:=false) (by simp) h.1 h.2
      RatWindow.Mini.plan12_checked (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num)
  have he : ∀ k ∈ ([3,2] : List ℤ), t ≠ (k:ℝ) := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · simpa using ex3
    · simpa using ex2
  have hb : Scenario Row1.mode [2] C l w t :=
    ⟨H,ht,he,by change false = true → C.AllA; simp,neBA H h (by positivity)⟩
  obtain ⟨h2,h3⟩ := initial H h.1 h.2
  rw [h2] at h3
  refine Branch1.n4_0 hb ?_ H.low
  refine first_pair H (z:=⟨[-1],[0,1],[1,1]⟩) (u:=⟨[-1,-1],[-1,0,1],[1,1]⟩) ?_ ?_
  · apply pair2 h2 <;> solve_entry
  apply pair3 h3 <;> solve_entry

theorem row2 (H : C.SingleMini l w) (ht : 0 < t) (h : C.BA l (1+t) (2*t)) :
    Atlas.Listed Atlas.singles (miniShape C.s w) := by
  by_cases ex2 : t=2
  · subst t
    exact RatWindow.Mini.by_tree H (aa:=false) (by simp) h.1 h.2
      RatWindow.Mini.plan22_checked (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num)
  have he : ∀ k ∈ ([2] : List ℤ), t ≠ (k:ℝ) := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl
    simpa using ex2
  have hb : Scenario Row2.mode [] C l w t :=
    ⟨H,ht,he,by change false = true → C.AllA; simp,neBA H h (by positivity)⟩
  obtain ⟨h2,h3⟩ := initial H h.1 h.2
  rw [h2] at h3
  refine Branch2.n4_0 hb ?_ H.low
  refine first_pair H (z:=⟨[-1],[0,1],[1,1]⟩) (u:=⟨[0,-2],[-1,-1,2],[1,1]⟩) ?_ ?_
  · apply pair2 h2 <;> solve_entry
  apply pair3 h3 <;> solve_entry

theorem row3 (H : C.SingleMini l w) (ht : 0 < t) (h : C.BA l 2 (2+t)) :
    Atlas.Listed Atlas.singles (miniShape C.s w) := by
  by_cases ex2 : t=2
  · subst t
    exact RatWindow.Mini.by_tree H (aa:=false) (by simp) h.1 h.2
      RatWindow.Mini.plan32_checked (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num)
  by_cases ex4 : t=4
  · subst t
    exact RatWindow.Mini.by_tree H (aa:=false) (by simp) h.1 h.2
      RatWindow.Mini.plan34_checked (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num)
  have he : ∀ k ∈ ([2,4] : List ℤ), t ≠ (k:ℝ) := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · simpa using ex2
    · simpa using ex4
  have hb : Scenario Row3.mode [] C l w t :=
    ⟨H,ht,he,by change false = true → C.AllA; simp,neBA H h (by positivity)⟩
  obtain ⟨h2,h3⟩ := initial H h.1 h.2
  rw [h2] at h3
  refine Branch3.n4_0 hb ?_ H.low
  refine first_pair H (z:=⟨[-1],[1],[2]⟩) (u:=⟨[-2,-1],[0,1],[2]⟩) ?_ ?_
  · apply pair2 h2 <;> solve_entry
  apply pair3 h3 <;> solve_entry

theorem row4 (H : C.SingleMini l w) (ht : 0 < t) (h : C.BA l (1+t) (2/t)) :
    Atlas.Listed Atlas.singles (miniShape C.s w) := by
  have he : ∀ k ∈ ([] : List ℤ), t ≠ (k:ℝ) := by
    simp
  have hb : Scenario Row4.mode [] C l w t :=
    ⟨H,ht,he,by change false = true → C.AllA; simp,neBA H h (by positivity)⟩
  obtain ⟨h2,h3⟩ := initial H h.1 h.2
  rw [h2] at h3
  refine Branch4.n4_0 hb ?_ H.low
  refine first_pair H (z:=⟨[-1],[0,1],[1,1]⟩) (u:=⟨[-2],[0,1,-1],[0,1,1]⟩) ?_ ?_
  · apply pair2 h2 <;> solve_entry
  apply pair3 h3 <;> solve_entry

theorem row5 (H : C.SingleMini l w) (ht : 0 < t) (hm : C.AllA) (h : C.AA l (2+t) 1) :
    Atlas.Listed Atlas.singles (miniShape C.s w) := by
  by_cases ex1 : t=1
  · subst t
    exact RatWindow.Mini.by_tree H (aa:=true) (fun _ => hm) h.1 h.2
      RatWindow.Mini.plan51_checked (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num)
  by_cases ex2 : t=2
  · subst t
    exact RatWindow.Mini.by_tree H (aa:=true) (fun _ => hm) h.1 h.2
      RatWindow.Mini.plan52_checked (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num)
  have he : ∀ k ∈ ([1,2] : List ℤ), t ≠ (k:ℝ) := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · simpa using ex1
    · simpa using ex2
  have hb : Scenario Row5.mode [] C l w t :=
    ⟨H,ht,he,fun _ => hm,neAA H h ht⟩
  obtain ⟨h2,h3⟩ := initial H h.1 h.2
  rw [h2] at h3
  refine Branch5.n4_0 hb ?_ H.low
  refine first_pair H (z:=⟨[-1],[2,1],[1]⟩) (u:=⟨[-1],[1,1],[1]⟩) ?_ ?_
  · apply pair2 h2 <;> solve_entry
  apply pair3 h3 <;> solve_entry

end Cert.Single.Mini

theorem IndexedSpokes.miniStarts : IndexedSpokes.MiniStarts where
  row0 := Cert.Single.Mini.row0
  row1 := Cert.Single.Mini.row1
  row2 := Cert.Single.Mini.row2
  row3 := Cert.Single.Mini.row3
  row4 := Cert.Single.Mini.row4
  row5 := Cert.Single.Mini.row5

end Directions.Critical
