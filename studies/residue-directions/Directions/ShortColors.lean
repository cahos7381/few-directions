/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.WeightedCap

/-!
# The short perfect colorings

We record just the edges needed to coordinatize a four- or six-point
hyperfocused arc. The argument uses the proper coloring alone.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.MarkedSlope.Proper

variable {τ γ : Type*} {J : Finset τ} {s : τ → τ → γ} {a b c d e f : τ}

theorem neq (h : Proper J s) (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : s a b ≠ s a c :=
  (h.inj a ha).ne (mem_erase.mpr ⟨hab.symm,hb⟩) (mem_erase.mpr ⟨hac.symm,hc⟩) hbc

theorem opposite (h : Proper J s) (ht : (allDirs s J).card ≤ J.card-1)
    (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d ∈ J, a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ s a b = s c d := by
  have hu : s a b ∈ spokes J s c := by
    rw [h.full hc ht]
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩
  obtain ⟨d,hd,he⟩ := mem_image.mp hu
  obtain ⟨hdc,hd⟩ := mem_erase.mp hd
  refine ⟨d,hd,?_,?_,hdc.symm,he.symm⟩
  · rintro rfl
    rw [h.symm c a] at he
    exact h.neq ha hb hc hab hac hbc he.symm
  rintro rfl
  rw [h.symm c b,h.symm a b] at he
  exact h.neq hb ha hc hab.symm hbc hac he.symm

theorem four_pair (h : Proper J s) (ht : (allDirs s J).card ≤ J.card-1)
    (hj : J = {a,b,c,d}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    s a b = s c d := by
  obtain ⟨x,hx,h₁,h₂,h₃,he⟩ := h.opposite ht
    (show a ∈ J by simp [hj]) (show b ∈ J by simp [hj]) (show c ∈ J by simp [hj]) hab hac hbc
  have hh : x = d := by simp only [hj,mem_insert,mem_singleton] at hx; grind
  rwa [hh] at he

theorem six_pair (h : Proper J s) (ht : (allDirs s J).card ≤ J.card-1)
    (hj : J = {a,b,c,d,e,f}) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (he : s a b = s c d) :
    s a b = s e f := by
  obtain ⟨x,hx,h₁,h₂,h₃,hx'⟩ := h.opposite ht
    (show a ∈ J by simp [hj]) (show b ∈ J by simp [hj]) (show e ∈ J by simp [hj]) hab hae hbe
  have h₄ : c ≠ x := by
    rintro rfl
    have hh := h.neq (show c ∈ J by simp [hj]) (show d ∈ J by simp [hj])
      (show e ∈ J by simp [hj]) hcd hce hde
    exact hh (he.symm.trans (hx'.trans (h.symm e c)))
  have h₅ : d ≠ x := by
    rintro rfl
    have hh := h.neq (show d ∈ J by simp [hj]) (show c ∈ J by simp [hj])
      (show e ∈ J by simp [hj]) hcd.symm hde hce
    exact hh ((h.symm d c).trans (he.symm.trans (hx'.trans (h.symm e d))))
  have hh : x = f := by simp only [hj,mem_insert,mem_singleton] at hx; grind
  rwa [hh] at hx'

theorem complete_six {τ : Type*} {J : Finset τ} {a b c d : τ} (hr : J.card = 6)
    (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J) (hd : d ∈ J)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e ∈ J, ∃ f ∈ J, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e ∧ a ≠ f ∧ b ≠ f ∧ c ≠ f ∧ d ≠ f ∧
      e ≠ f ∧ J = {a,b,c,d,e,f} := by
  let T : Finset τ := {a,b,c,d}
  have hs : T ⊆ J := by intro x hx; simp only [T,mem_insert,mem_singleton] at hx; grind
  have he : (J \ T).card = 2 := by
    rw [card_sdiff_of_subset hs,hr]
    simp [T,hab,hac,had,hbc,hbd,hcd]
  obtain ⟨e,f,hef,he⟩ := card_eq_two.mp he
  have he' : e ∈ J \ T := by simp [he]
  have hf' : f ∈ J \ T := by simp [he]
  obtain ⟨heJ,heT⟩ := mem_sdiff.mp he'
  obtain ⟨hfJ,hfT⟩ := mem_sdiff.mp hf'
  simp only [T,mem_insert,mem_singleton] at heT hfT
  have hj := union_sdiff_of_subset hs
  rw [he] at hj
  have hu : T ∪ {e,f} = {a,b,c,d,e,f} := by
    ext x
    simp only [T,mem_union,mem_insert,mem_singleton,or_assoc]
  refine ⟨e,heJ,f,hfJ,?_,?_,?_,?_,?_,?_,?_,?_,hef,hj.symm.trans hu⟩
  all_goals grind

/-- Any initial triangle can be used to label the six vertices. -/
theorem six (h : Proper J s) (ht : (allDirs s J).card ≤ J.card-1) (hr : J.card = 6)
    (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d ∈ J, ∃ e ∈ J, ∃ f ∈ J, J = {a,b,c,d,e,f} ∧ a ≠ f ∧
      s a b = s c d ∧ s a b = s e f ∧ s a c = s b e ∧ s a c = s d f ∧
      s b c = s a f ∧ s b c = s d e ∧ s a d = s b f := by
  obtain ⟨d,hd,had,hbd,hcd,h₁⟩ := h.opposite ht ha hb hc hab hac hbc
  obtain ⟨e,he,hae,hce,hbe,h₂⟩ := h.opposite ht ha hc hb hac hab hbc.symm
  obtain ⟨g,hg,k,hk,hag,hbg,hcg,hdg,hak,hbk,hck,hdk,hgk,hJ⟩ :=
    complete_six hr ha hb hc hd hab hac had hbc hbd hcd
  have h₃ := h.six_pair ht hJ hab hag hbg hcd hcg hdg h₁
  have hde : d ≠ e := by
    rintro rfl
    have hJ' : J = {a,c,b,d,g,k} := by rw [hJ]; ext; simp only [mem_insert,mem_singleton]; grind
    have hv := h.six_pair ht hJ' hac hag hcg hbd hbg hdg h₂
    exact h.neq ha hb hc hab hac hbc (h₃.trans hv.symm)
  have use_ef : ∃ f ∈ J, a ≠ f ∧ b ≠ f ∧ c ≠ f ∧ d ≠ f ∧ e ≠ f ∧ J = {a,b,c,d,e,f} := by
    have ho : e = g ∨ e = k := by simp only [hJ,mem_insert,mem_singleton] at he; grind
    rcases ho with rfl | rfl
    · exact ⟨_,hk,hak,hbk,hck,hdk,hgk,hJ⟩
    exact ⟨_,hg,hag,hbg,hcg,hdg,hgk.symm,by rw [hJ]; ext; simp only [mem_insert,mem_singleton]; grind⟩
  obtain ⟨f,hf,haf,hbf,hcf,hdf,hef,hJ'⟩ := use_ef
  have h₄ := h.six_pair ht hJ' hab hae hbe hcd hce hde h₁
  have h₅ := h.six_pair ht
    (show J = {a,c,b,e,d,f} by rw [hJ']; ext; simp only [mem_insert,mem_singleton]; grind)
    hac had hcd hbe hbd hde.symm h₂
  have h₆ : s b c = s a f := by
    obtain ⟨u,hu,hbu,hcu,hau,hu'⟩ := h.opposite ht hb hc ha hbc hab.symm hac.symm
    have ho : u = d ∨ u = e ∨ u = f := by simp only [hJ',mem_insert,mem_singleton] at hu; grind
    rcases ho with rfl | rfl | rfl
    · have hv := h.six_pair ht
        (show J = {b,c,a,u,e,f} by rw [hJ']; ext; simp only [mem_insert,mem_singleton]; grind)
        hbc hbe hce hau hae hde hu'
      exact False.elim (h.neq hb ha hc hab.symm hbc hac
        ((h.symm b a).trans (h₄.trans hv.symm)))
    · have hv := h.six_pair ht
        (show J = {b,c,a,u,d,f} by rw [hJ']; ext; simp only [mem_insert,mem_singleton]; grind)
        hbc hbd hcd hau had hde.symm hu'
      exact False.elim (h.neq hc ha hb hac.symm hbc.symm hab
        ((h.symm c a).trans (h₅.trans (hv.symm.trans (h.symm b c)))))
    exact hu'
  have h₇ := h.six_pair ht
    (show J = {b,c,a,f,d,e} by rw [hJ']; ext; simp only [mem_insert,mem_singleton]; grind)
    hbc hbd hcd haf had hdf.symm h₆
  refine ⟨d,hd,e,he,f,hf,hJ',haf,h₁,h₄,h₂,h₅,h₆,h₇,?_⟩
  obtain ⟨u,hu,hau,hdu,hbu,hu'⟩ := h.opposite ht ha hd hb had hab hbd.symm
  have ho : u = c ∨ u = e ∨ u = f := by simp only [hJ',mem_insert,mem_singleton] at hu; grind
  rcases ho with rfl | rfl | rfl
  · exact False.elim (h.neq ha hd hf had haf hdf (hu'.trans h₆))
  · exact False.elim (h.neq ha hd hc had hac hcd.symm (hu'.trans h₂.symm))
  exact hu'

end Directions.MarkedSlope.Proper
