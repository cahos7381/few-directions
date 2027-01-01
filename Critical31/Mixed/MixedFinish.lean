/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedInitial
public import Critical31.Extreme.ExtremeRayEnd
public import Critical31.Spokes.CentrexRepeated

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes) {l : ℤ}

theorem short_initial (G : MixedGraph) (ht : C.T=1)
    (hn : ¬C.FourSingles) (hw : 25 ≤ C.weight)
    (hd : 1 < C.d l) (hu : C.d (l+1)=1)
    (hq : (C.chartPt l 0 1).re=2 ∨ (C.chartPt l 0 1).re=3) (hl : C.d l ≤ 3) : False := by
  obtain ⟨m,W,h₀,hh⟩ := C.choose_span (t:=2) (k:=22) (by decide) hd (by decide) (by omega)
  have h₁ := W.single_next hu
  have hlen := W.length_three (by omega)
  obtain ⟨r,z,H⟩ := G.seed (W.window ht hn) h₀ h₁ hq hh
  rw [C.shift_chart] at H
  exact C.no_active G hw ht hn ⟨r,_,_,z,W.drop 1 (by omega) (Or.inl (by decide)),H⟩

theorem long_bound (G : MixedGraph) (ht : C.T=1)
    (hn : ¬C.FourSingles)
    (hd : 4 ≤ C.d l) (hu : C.d (l+1)=1)
    (hq : (C.chartPt l 0 1).re=2 ∨ (C.chartPt l 0 1).re=3) : C.weight < C.d l+5 := by
  by_contra! hl
  obtain ⟨m,W,h₀,hh⟩ := C.choose_span (t:=4) (k:=5) (by decide) hd (by decide) hl
  have h₁ := W.single_next hu
  have H := W.window ht hn
  have he := G.long H h₀ h₁ hq (by omega)
  have ht' : ∑ i ∈ range (m.length-1), n m (i+1) = m.length-1 := by
    calc
      _ = ∑ _i ∈ range (m.length-1), 1 := by
        apply sum_congr rfl
        intro i hi
        exact (he _ (by omega) (by have := mem_range.mp hi;omega)).1
      _ = _ := by simp
  have hm := W.two
  rw [n_sum_tail (by omega),ht'] at hh
  have hlen : 1+4 < m.length := by omega
  have hi (i : ℕ) (hi : 0 < i) (hi' : i ≤ 4) := he i hi (by omega)
  apply H.no_four 1 hlen (Or.inl (by decide)) h₁
    (hi 2 (by decide) (by decide)).1 (hi 3 (by decide) (by decide)).1
    (hi 4 (by decide) (by decide)).1
  have h (i : ℕ) (h : 0 < i) (h' : i ≤ 4) := (hi i h h').2
  change Directions.turn (C.chartPt l 1 0) (C.chartPt l 2 0) (C.chartPt l 3 0) = 0 ∧
    Directions.turn (C.chartPt l 2 0) (C.chartPt l 3 0) (C.chartPt l 4 0) = 0
  simp only [Directions.turn,det,Complex.sub_im,h 1 (by decide) (by decide),
    h 2 (by decide) (by decide),h 3 (by decide) (by decide),h 4 (by decide) (by decide),
    sub_self,mul_zero,zero_mul,and_self]

theorem long_row (G : MixedGraph) (ht : C.T=1)
    (hn : ¬C.FourSingles) (hd : 4 ≤ C.d l) (hu : C.d (l+1)=1)
    (hq : (C.chartPt l 0 1).re=2 ∨ (C.chartPt l 0 1).re=3)
    (hl : C.d l+3 ≤ C.weight) : C.ParallelRow l := by
  have hh := C.long_bound G ht hn hd hu hq
  have W := C.start_span (t:=4) (by decide) hd
  have hs := C.start_sum (t:=4) (by decide) hd
  have H := G.long (W.window ht hn) rfl (W.single_next hu) hq (by omega)
  intro j hj hj' a ha
  let k := (j-l).toNat
  have hk : 0 < k := by unfold k;omega
  have hk' : k < C.s := by unfold k;omega
  have he : l+k=j := by unfold k;omega
  obtain ⟨hc,hp⟩ := H k hk (by rwa [C.start_length])
  rw [C.start_n hk hk',he] at hc
  rw [C.A_of_d_eq_one hc,mem_singleton] at ha
  rw [ha,one_smul]
  rw [chartPt,pt_zero,he] at hp
  change det (C.p l) (C.p j) / det (C.p l) (C.p (l+1)) = 1 at hp
  exact (div_eq_one_iff_eq (C.adj_pos _).ne').mp hp

theorem repeated_classify (S : MixedSymbolic) (G : MixedGraph)
    (hs : 3 ≤ C.s) (hw : 25 ≤ C.weight) (hd : ∃ i : ℤ, 1 < C.d i) :
    C.T=1 ∧ (C.FourSingles ∨ ∃ i, C.ParallelRow i) := by
  obtain ⟨ht,l,hi,hu⟩ := C.repeated_transition hs (by omega) hd
  refine ⟨ht,or_iff_not_imp_left.mpr fun hn => ⟨l,?_⟩⟩
  by_cases h : C.weight ≤ C.d l + 2
  · exact C.two_exterior hs ht hw hi hu h
  have hl : C.d l+3 ≤ C.weight := by omega
  have hq := C.lambda_two_or_three S hs ht hn hw hi hu hl
  by_cases hk : C.d l ≤ 3
  · exact (C.short_initial G ht hn hw hi hu hq hk).elim
  exact C.long_row G ht hn (by omega) hu hq hl

end IndexedSpokes

end Directions.Critical
