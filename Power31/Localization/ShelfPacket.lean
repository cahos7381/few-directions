/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfTournament
public import Power31.Localization.ShelfSparse

/-!
# Six nearby wires with no mutual meetings give two fixed companions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


/-- Each pair can meet the rank bound at its own time near the central label. -/
def Packet (P : Finset ℂ) (L H R : ℕ) (e : ℂ × ℂ) : Prop :=
  let t := tick P e.1 e.2
  ∃ U ⊆ P, 6 ≤ U.card ∧ (∀ x ∈ U, Hits P H t e.2 x) ∧
    ∀ x ∈ U, ∀ u ∈ U, x ≠ u →
      ¬Close R t (tick P x u) ∧
      ∃ c, Close H t c ∧ |place P c u - place P c x| ≤ ↑L

def packets (P : Finset ℂ) (L H R : ℕ) :=
  P.offDiag.filter (Packet P L H R)

def records (P : Finset ℂ) (S L H : ℕ) :=
  doubles P S L P.card (2*H) true ∪ doubles P S L P.card (2*H) false

theorem same_parent (hs : 0 < S) (ht : t/S = k) (hr : S*S ≤ R)
    (h : ¬Close R t j) : ¬(k/S*S*S ≤ j ∧ j < (k/S+1)*S*S) := by
  obtain ⟨h₁,h₂⟩ := parent_bounds hs k
  obtain ⟨ht₁,ht₂⟩ := (block_iff hs).mp ht
  have hrw : (k/S+1)*S*S = k/S*S*S+S*S := by ring
  rw [hrw] at h₂ ⊢
  unfold Close at h
  omega

theorem Hits.shift (h : Hits P H t y x) (h' : Hits P H t y u) :
    Hits P (2*H) (tick P u y) y x := by
  obtain ⟨hx,h₁⟩ := h
  obtain ⟨_,h₂⟩ := h'
  refine ⟨hx,?_⟩
  unfold Close at *
  omega

theorem Packet.record (hc : Rank.Projection.Clean P) (hs : 0 < S) (hr : S*S ≤ R)
    (he : e ∈ P.offDiag) (hp : Packet P L H R e)
    (hb : ¬border S H (tick P e.1 e.2)) :
    ∃ w ∈ records P S L H, e.2 = w.2 ∧ Close H (tick P w.1 w.2) (tick P e.1 e.2) := by
  obtain ⟨U,hu,hn,hy,hp⟩ := hp
  let t := tick P e.1 e.2
  let k := t/S
  have ht : t/S = k := rfl
  have hh : ∀ x ∈ U, ∀ u ∈ U, x ≠ u →
      ∃ up, u ∈ pool P S L P.card k up x ∨ x ∈ pool P S L P.card k up u := by
    intro x hx u hu' hne
    obtain ⟨hf,c,hc',hd⟩ := hp x hx u hu' hne
    obtain ⟨ha,hb'⟩ := (block_iff hs).mp ((Angles.core hs hb hc').trans ht)
    obtain ⟨ha₀,hb₀⟩ := parent_bounds hs k
    exact point_pair hc hs (hu hx) (hu hu') (ha₀.trans ha) (hb'.le.trans hb₀) hne
      (same_parent hs ht hr hf) hd
  obtain ⟨up,x,hx,u,hu',v,hv',h₁,h₂,hn⟩ := star hn hh
  have ht' := hy x hx
  have hk : tick P x e.2/S = k := (Angles.core hs hb ht'.2).trans ht
  have hd : Double P S L P.card (2*H) up (x,e.2) := by
    unfold Double
    dsimp only
    rw [hk]
    exact ⟨u,h₁,v,h₂,hn,(hy _ hu').shift ht',(hy _ hv').shift ht'⟩
  have hmem : (x,e.2) ∈ doubles P S L P.card (2*H) up :=
    mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu hx,(mem_offDiag.mp he).2.1,ht'.1⟩,hd⟩
  refine ⟨(x,e.2),?_,rfl,ht'.2.2,ht'.2.1⟩
  cases up
  · exact mem_union_right _ hmem
  exact mem_union_left _ hmem

theorem short_batch (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Short P K e) (hf : ∀ e ∈ E, e.2 = y ∧ Close H t (tick P e.1 e.2)) :
    E.card ≤ K*(2*H+1) := by
  let J := Icc (t-H) (t+H)
  let Z := ({(y,0)} : Finset (ℂ × ℕ))
  let S := (slopeSet P).card+1
  let F := E.image Prod.swap
  have hF (e) (h : e ∈ F) : Short P K e ∧ e.1 = y ∧ Close H t (tick P e.1 e.2) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨(he _ hp).swap,(hf _ hp).1,by
      rw [Prod.fst_swap,Prod.snd_swap,tick_symm];exact (hf _ hp).2⟩
  have hl (e) (h : e ∈ F) : tick P e.1 e.2 < S := by
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (hF _ h).1.1
    have hw : Wiring.Edge P (tick P e.1 e.2) e.1 e.2 := ⟨hx,hy,hne,rfl⟩
    exact Nat.lt_succ_of_lt hw.bound
  have hb (e) (h : e ∈ F) : blockKey P S e ∈ Z := by
    rw [blockKey,Nat.div_eq_of_lt (hl e h),(hF _ h).2.1]
    exact mem_singleton_self _
  have hj (e) (h : e ∈ F) : tick P e.1 e.2%S ∈ J := by
    rw [Nat.mod_eq_of_lt (hl e h)]
    have hh := (hF _ h).2.2
    unfold Close at hh
    exact mem_Icc.mpr ⟨by omega,hh.2⟩
  have hb' := Angles.charge hc (fun _ h => (hF _ h).1) hb hj
  unfold F Z J at hb'
  rw [card_image_of_injective _ Prod.swap_injective,card_singleton,one_mul,Nat.card_Icc] at hb'
  exact hb'.trans (Nat.mul_le_mul_left _ (by omega))

theorem record_bound (hc : Rank.Projection.Clean P) (hs : 0 < S) (hr : S*S ≤ R)
    (he : ∀ e ∈ E, Short P K e) (hp : ∀ e ∈ E, Packet P L H R e)
    (hb : ∀ e ∈ E, ¬border S H (tick P e.1 e.2)) :
    E.card ≤ K*(2*H+1)*(records P S L H).card := by
  choose! f hf hm using (fun e h => (hp e h).record hc hs hr (he e h).1 (hb e h))
  apply card_le_mul_card_image_of_maps_to (f:=f) hf
  intro w _
  apply short_batch (y:=w.2) (t:=tick P w.1 w.2) hc
  · exact fun _ h => he _ (mem_filter.mp h).1
  intro e h
  obtain ⟨he,rfl⟩ := mem_filter.mp h
  exact hm _ he

end Directions.BandGap.Lift.Shelves
