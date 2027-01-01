/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfPick
public import Frontier.Flows.DuoWords

/-!
# The two chosen anchors give a legal three-direction word
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


open _root_.Directions.BandGap.Lift.Duo Views.Spread
variable {f g : ℂ → ℂ}

def stash (P : Finset ℂ) (S L M k : ℕ) (x : ℂ) :=
  roster P (k/S*S*S) ((k/S+1)*S*S) L M x

def pool (P : Finset ℂ) (S L M k : ℕ) (up : Bool) (x : ℂ) :=
  (stash P S L M k x).filter fun z => z ∈ P ∧ Aside P (k*S) ((k+1)*S) up x z

def anchor (P : Finset ℂ) (S L M k : ℕ) (up : Bool) (x : ℂ) :=
  pair (pool P S L M k up x) (position P (k*S) up)

def firstRay (P : Finset ℂ) (S L M k : ℕ) (up : Bool) (x : ℂ) :=
  (anchor P S L M k up x).1

def secondRay (P : Finset ℂ) (S L M k : ℕ) (up : Bool) (x : ℂ) :=
  (anchor P S L M k up x).2

/-- Both companions belong to the fixed list and see the same target at close labels. -/
def Double (P : Finset ℂ) (S L M H : ℕ) (up : Bool) (e : ℂ × ℂ) : Prop :=
  let t := tick P e.1 e.2
  let U := pool P S L M (t/S) up e.1
  ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ Hits P H t e.2 u ∧ Hits P H t e.2 v

structure Word (P : Finset ℂ) (H : ℕ) (f g : ℂ → ℂ) (e : ℂ × ℂ) : Prop where
  src : e.1 ∈ P
  tgt : e.2 ∈ P
  edge : e.1 ≠ e.2
  fst : f e.1 ∈ P
  snd : g e.1 ∈ P
  triple_ne : e.1 ≠ f e.1 ∧ e.1 ≠ g e.1 ∧ f e.1 ≠ g e.1
  turn_ne : Directions.turn e.1 (f e.1) e.2 ≠ 0
  first_hit : Hits P H (tick P e.1 e.2) e.2 (f e.1)
  second_hit : Hits P H (tick P e.1 e.2) e.2 (g e.1)

theorem Aside.turn_ne (h : Aside P i j up x z) (hc : Rank.Projection.Clean P)
    (hx : x ∈ P) (hz : z ∈ P) (hxy : x ≠ y)
    (ha : i ≤ tick P x y) (hb : tick P x y < j) : Directions.turn x z y ≠ 0 := by
  intro he
  have ht : tick P x z = tick P x y := by
    have h' := (collinear_iff_code h.ne hxy).mp ((collinear_iff_turn h.ne hxy).mpr he)
    rw [tick,tick,slope,slope,h']
  exact h.avoids hc hx hz (ht.symm ▸ ha) (ht.symm ▸ hb)

theorem core_bounds (_hs : 0 < S) (hb : ¬border S H t) (hk : t/S = k) :
    k*S ≤ t-H ∧ t+H+1 ≤ (k+1)*S := by
  have hm := Nat.mod_add_div t S
  rw [hk,mul_comm] at hm
  unfold border at hb
  rw [add_mul,one_mul]
  omega

theorem to_word (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : e ∈ P.offDiag) (hk : tick P e.1 e.2/S = k)
    (hd : Double P S L M H up e) (hb : ¬border S H (tick P e.1 e.2))
    (hf : stable P (stash P S L M k e.1) (k*S) ((k+1)*S)) :
    Word P H (firstRay P S L M k up) (secondRay P S L M k up) e := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp he
  let U := pool P S L M k up e.1
  have hp : ∀ z ∈ U, z ∈ P ∧ Aside P (k*S) ((k+1)*S) up e.1 z :=
    fun _ hz => (mem_filter.mp hz).2
  have ht : stable P U (k*S) ((k+1)*S) :=
    fun _ hu _ hv => hf _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1
  unfold Double at hd
  dsimp only at hd
  rw [hk] at hd
  obtain ⟨u,hu,v,hv,hn,hy₁,hy₂⟩ := hd
  obtain ⟨hi,hj⟩ := core_bounds hs hb hk
  obtain ⟨hr₁,hr₂,hr₃,hr₄,hr₅⟩ := hits_pair hc hx hy hp hi hj ht
    ⟨hne,by unfold Close;omega⟩ hu hv hn hy₁ hy₂
  obtain ⟨h₁,h₁'⟩ := hp _ hr₁
  obtain ⟨h₂,h₂'⟩ := hp _ hr₂
  obtain ⟨ha,hb⟩ := (block_iff hs).mp hk
  exact ⟨hx,hy,hne,h₁,h₂,⟨h₁'.ne,h₂'.ne,hr₃⟩,h₁'.turn_ne hc hx h₁ hne ha hb,hr₄,hr₅⟩

theorem words_sample (he : ∀ e ∈ E, Word P H f g e) : Sample E f g := by
  refine ⟨fun _ _ h => (he _ h).triple_ne,fun _ _ h => (he _ h).turn_ne,?_⟩
  intro x y h
  have w := he (x,y) h
  simp only [Tri.pts,triple,mem_insert,mem_singleton]
  exact fun h' => h'.elim w.edge.symm (fun h' =>
    h'.elim w.first_hit.1.symm w.second_hit.1.symm)

end Directions.BandGap.Lift.Shelves
