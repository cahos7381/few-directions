module

public import Addenda.Asymptotics.Anti28Affine

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open Wiring

variable {ι : Type*} {p q : ι → V} {F : V → ℝ} {r : ℕ} {S : Finset ι}

/-- If more than 2r+4 points lie on a conic, every degree-r opposite
assignment is supported on that conic. -/
theorem Active.on_conic {i : ι} (ha : Active p r i) (hg : NoThree p)
    (hf : Form 2 F) (hn : ∃ Y, F Y ≠ 0) (hz : ∀ j∈S, F (p j)=0)
    (hs : 2*r+4 < S.card) : F (p i) = 0 := by
  by_contra ho
  have hc : 4<S.card := by omega
  obtain ⟨q,⟨hq⟩⟩ := Frame.standardize hg hc hf hn hz
  obtain ⟨U,j,hN,hj⟩ := hq.params hg hc hz
  obtain ⟨T,ht,Y,hY⟩ := hq.toChart.active ha
  have hu : Param.Template U r (fun s => T (j s)) := by
    constructor
    · intro s h
      rw [← hj _ h]
      exact ⟨ht.form _,ht.shift _⟩
    intro s h t h'
    rw [← hj _ h,← hj _ h']
    exact ht.swap _ _
  apply hY
  apply hu.outside_zero (by omega) ((hq.outside i).mpr ho)
    (F:=T i) ⟨ht.form i,ht.shift i⟩
  intro s h
  rw [← hj _ h]
  exact ht.swap _ _

variable {P Q : Finset ℂ}

/-- Every point occurs in the support of the canonical missing-slope system. -/
theorem jet_active (hp : Regular P) (hr : 1≤Jet.deficit P) (i : ↥P) :
    Active (vertices P) (Jet.deficit P) i := by
  apply active_of_opposite hp hr (W:=Jet.weight P)
    (fun _ hx => (Jet.weight_degree hp hx).le)
    (fun _ hx _ hy hne => Jet.opposite hp hx hy hne rfl) i.property
  intro he
  have h := Jet.fundamental hp i.property
  rw [he,zero_mul] at h
  exact Jet.packet_ne _ h.symm

/-- Amplification at a linear threshold, without any small-degree bound. -/
theorem jet_amplify (hp : Regular P) (hr : 1≤Jet.deficit P) (hq : Q ⊆ P)
    (hc : OnConic Q) (hs : 2*Jet.deficit P+4 < Q.card) : OnConic P := by
  obtain ⟨F,hF,hn,hz⟩ := on_conic_iff.mp hc
  let S := univ.filter (fun i : ↥P => F (vertices P i)=0)
  have hsize : Q.card ≤ S.card := by
    change Q.card ≤ (P.attach.filter fun i => F (vertex i.val)=0).card
    rw [filter_attach (fun z => F (vertex z)=0),card_map,card_attach]
    exact card_le_card (fun z hz' => mem_filter.mpr ⟨hq hz',hz _ hz'⟩)
  exact on_conic_iff.mpr ⟨F,hF,hn,fun z hm =>
    (jet_active hp hr ⟨z,hm⟩).on_conic (no_three hp.gen) hF hn
      (fun _ h => (mem_filter.mp h).2) (hs.trans_le hsize)⟩

theorem jet_conic (hp : Regular P) (hr : 1≤Jet.deficit P)
    (hs : (Jet.deficit P+1)*(3*Jet.deficit P-1)<P.card) : OnConic P := by
  obtain ⟨Q,hq,hc,hN⟩ := jet_near hp hr hs
  by_cases he : Jet.deficit P = 1
  · rw [he] at hN
    rwa [←eq_of_subset_of_card_le hq (by omega)]
  have h := Nat.mul_le_mul_left (Jet.deficit P+1) (show 5≤3*Jet.deficit P-1 by omega)
  exact jet_amplify hp hr hq hc (by omega)

end Directions.Anti
