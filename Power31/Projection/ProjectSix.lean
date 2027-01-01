/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Projection.ProjectOutside

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.AffineConic

variable {ι : Type*} {S : Finset ι} {V : Submodule ℝ (ι → ℝ)}
  {x y h u v : ι → ℝ} {a b c d e f : ι}

namespace Tetra

variable (t : Tetra S V x y a b c d)

theorem dead (g : Chart S V x y) (he : Outer S a b c d e) (hf : Outer S a b c d f)
    (hne : e ≠ f) (ho : Exceptional (t.D e)) : t.D f = 0 := by
  by_contra hh
  exact ho.2 ((t.shared g he hf hne).2.2.2 ho.1 hh).1

theorem nod (g : Chart S V x y) (hf : Outer S a b c d f) (hz : t.D f = 0) :
    t.A f ≠ 0 ∧ t.B f ≠ 0 ∧ t.C f ≠ 0 := by
  obtain ⟨ha,hb,hc⟩ := t.support g hf
  exact ⟨fun h => (ha h).2.2 hz,fun h => (hb h).2 hz,fun h => hc h hz⟩

theorem full (g : Chart S V x y) (he : Outer S a b c d e) (hf : Outer S a b c d f)
    (hne : e ≠ f) (ho : Exceptional (t.D e)) : S = {a,e,b,c,d,f} := by
  have h₀ := t.dead g he hf hne ho
  obtain ⟨h₁,h₂,h₃⟩ := t.nod g hf h₀
  ext z
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hz
    by_contra! h
    obtain ⟨ha,he',hb,hc,hd,hf'⟩ := h
    have hZ : Outer S a b c d z := ⟨hz,ha,hb,hc,hd⟩
    have h₄ := t.dead g he hZ he'.symm ho
    obtain ⟨h₅,h₆,h₇⟩ := t.nod g hZ h₄
    obtain ⟨hA,hB,hC,_⟩ := t.shared g hf hZ hf'.symm
    linarith only [t.total f,h₀,(hA h₁ h₅).1,(hB h₂ h₆).1,(hC h₃ h₇).1]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact t.ma
  · exact he.1
  · exact t.mb
  · exact t.mc
  · exact t.md
  exact hf.1

theorem trap (g : Chart S V x y) (he : Outer S a b c d e) (hf : Outer S a b c d f)
    (hne : e ≠ f) (ho : Exceptional (t.D e)) (hh : h ∈ V)
    (ha : h a = 0) (hb : h b = 0) (hc : h c = 0) (hd : h d = 0) : h f = 0 := by
  by_contra hff
  have h₀ := t.dead g he hf hne ho
  obtain ⟨s,hs⟩ := Finset.exists_notMem ({0,(0-t.D e)/h e,(1-t.D e)/h e} : Finset ℝ)
  simp only [mem_insert,mem_singleton,not_or] at hs
  let k (z) := t.D z+s*h z
  have ht (r : ℝ) (hr : t.D e ≠ r) (hr' : s ≠ (r-t.D e)/h e) : k e ≠ r := by
    intro he
    unfold k at he
    by_cases hz : h e = 0
    · exact hr (by simpa [hz] using he)
    exact hr' ((eq_div_iff hz).mpr (by linarith only [he]))
  have hk : Mark V k a b c d := by
    obtain ⟨hv,h₁,h₂,h₃,h₄⟩ := t.vd
    exact ⟨add_mem hv (left_mem hh s),by simp [k,h₁,ha],by simp [k,h₂,hb],
      by simp [k,h₃,hc],by simp [k,h₄,hd]⟩
  have hf' : k f ≠ 0 := by simpa [k,h₀] using mul_ne_zero hs.1 hff
  have he' := g.level t.ma t.mb t.mc t.md t.vb.ne.1 t.vc.ne.1 t.vc.ne.2.1 hk he hf
    hne (ht _ ho.1 hs.2.1) hf'
  exact ht _ ho.2 hs.2.2 he'.1

theorem paired (g : Chart S V x y) (he : Outer S a b c d e) (hf : Outer S a b c d f)
    (hne : e ≠ f) (ho : Exceptional (t.D e)) (hA : t.A e = 0) : Paired S V := by
  have hD := t.dead g he hf hne ho
  have hS := t.full g he hf hne ho
  obtain ⟨hB,hC,_⟩ := (t.support g he).1 hA
  obtain ⟨hAf,hBf,hCf⟩ := t.nod g hf hD
  obtain ⟨_,hb,hc,_⟩ := t.shared g he hf hne
  obtain ⟨hb,hb'⟩ := hb hB hBf
  obtain ⟨hc,hc'⟩ := hc hC hCf
  have hd : t.D e = -1 := by linarith only [t.total e,hA,hb,hc]
  have ha : t.A f = -1 := by linarith only [t.total f,hD,hb',hc']
  refine ⟨?_,d,e,b,c,a,f,?_,?_⟩
  · rw [hS]
    obtain ⟨_,hea,heb,hec,hed⟩ := he
    obtain ⟨_,hfa,hfb,hfc,hfd⟩ := hf
    simp [card_insert_of_notMem,hea.symm,heb,hec,hed,hfa.symm,hfb.symm,hfc.symm,
      hfd.symm,t.vb.ne.1,t.vc.ne.1,t.vc.ne.2.1,t.vd.ne.1,t.vd.ne.2.1,t.vd.ne.2.2,hne]
  · rw [hS]
    ext z
    simp only [mem_insert,mem_singleton]
    tauto
  intro h hh
  let r (z) := h z-(t.A z*h a+t.B z*h b+t.C z*h c+t.D z*h d)
  have hr : r ∈ V := sub_mem hh (add_mem (add_mem (add_mem (right_mem t.va.1 _)
    (right_mem t.vb.1 _)) (right_mem t.vc.1 _)) (right_mem t.vd.1 _))
  obtain ⟨_,ab,ac,ad,aa⟩ := t.va
  obtain ⟨_,ba,bc,bd,bb⟩ := t.vb
  obtain ⟨_,ca,cb,cd,cc⟩ := t.vc
  obtain ⟨_,da,db,dc,dd⟩ := t.vd
  have ra : r a = 0 := by simp [r,aa,ba,ca,da]
  have rb : r b = 0 := by simp [r,ab,bb,cb,db]
  have rc : r c = 0 := by simp [r,ac,bc,cc,dc]
  have rd : r d = 0 := by simp [r,ad,bd,cd,dd]
  have hrf := t.trap g he hf hne ho hr ra rb rc rd
  have ho' : Exceptional (t.rotate.D f) := by
    change Exceptional (t.A f)
    norm_num [Exceptional,ha]
  have hre := t.rotate.trap g (e:=f) (f:=e) (by unfold Outer at *; tauto)
    (by unfold Outer at *; tauto) hne.symm ho' hr rb rc rd ra
  simp only [r,hA,hb,hc,hd,ha,hb',hc',hD] at hre hrf
  constructor <;> linarith only [hre,hrf]


theorem choose_first (g : Chart S V x y) (he : Outer S a b c d e)
    (hf : Outer S a b c d f) (hne : e ≠ f) (ho : Exceptional (t.D e)) : Paired S V := by
  have hD := t.dead g he hf hne ho
  obtain ⟨hAf,hBf,hCf⟩ := t.nod g hf hD
  by_cases hA : t.A e = 0
  · exact t.paired g he hf hne ho hA
  by_cases hB : t.B e = 0
  · exact t.spin.paired g (by unfold Outer at *; tauto)
      (by unfold Outer at *; tauto) hne ho hB
  by_cases hC : t.C e = 0
  · exact t.spin.spin.paired g (by unfold Outer at *; tauto)
      (by unfold Outer at *; tauto) hne ho hC
  obtain ⟨ha,hb,hc,_⟩ := t.shared g he hf hne
  exfalso
  linarith only [t.total f,hD,(ha hA hAf).2,(hb hB hBf).2,(hc hC hCf).2]

include t in
theorem six (g : Chart S V x y) (hn : 6 ≤ S.card) : Paired S V := by
  have h₀ : {a,b,c,d} ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨t.ma,t.mb,t.mc,t.md⟩
  have h₁ : ({a,b,c,d} : Finset ι).card = 4 := by
    simp [card_insert_of_notMem,t.vb.ne.1,t.vc.ne.1,t.vc.ne.2.1,t.vd.ne.1,
      t.vd.ne.2.1,t.vd.ne.2.2]
  have h₂ := card_sdiff_add_card_eq_card h₀
  obtain ⟨e,he,f,hf,hne⟩ := one_lt_card.mp (show 1 < (S \ {a,b,c,d}).card by omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at he hf
  change Outer S a b c d e at he
  change Outer S a b c d f at hf
  rcases t.atypical g he with ha|hb|hc|hd
  · exact t.rotate.choose_first g (by unfold Outer at *; tauto) (by unfold Outer at *; tauto) hne ha
  · exact t.rotate.rotate.choose_first g (by unfold Outer at *; tauto)
      (by unfold Outer at *; tauto) hne hb
  · exact t.rotate.rotate.rotate.choose_first g (by unfold Outer at *; tauto)
      (by unfold Outer at *; tauto) hne hc
  exact t.choose_first g he hf hne hd

end Tetra

/-- In a space of allowed coordinates, every pair gives a co-conic picture
and one pair is in general position. Then either all coordinates are affine
combinations of this pair, or the entire configuration has six points
forming three opposite pairs for every coordinate simultaneously. -/
theorem Chart.classification (g : Chart S V x y) (hn : 6 ≤ S.card) :
    Flat S V x y ∨ Paired S V := by
  by_cases h : Flat S V x y
  · exact Or.inl h
  obtain ⟨a,b,c,d,⟨t⟩⟩ := g.exists_tetra (by omega) h
  exact Or.inr (t.six g hn)

theorem Chart.seven (g : Chart S V x y) (hn : 7 ≤ S.card) : Flat S V x y :=
  (g.classification (by omega)).resolve_right fun h => by have := h.1; omega


end Directions.BandGap.Lift.AffineConic
