module

public import Lift30.Flows.MarkedFrame
public import Lift30.Incidence.TangentSupply

/-! # Labelled frames supplied by the six candidate boxes

All edges keep their actual labels. Equal time coordinates do not
identify labels, and the shortening step uses the specified exchange.
-/

@[expose] public section

noncomputable section
namespace Lift30

variable {I J : Type*} {v u : I → ℝ} {τ : J → ℝ} {E : I → I → J → Prop}
    {W : Set J} {w : Fin 6 → ℝ} {h g η ρ M Z t : ℝ} {p q r : I}

namespace TangentSupply

variable (D : TangentSupply v u τ E W w h g η ρ M)
include D

theorem box_frame (hsym : ∀ i j k, E i j k → E j i k)
    (ht : M < |t|) (hbox : RichBoxes v u w h g ρ Z t)
    (hp : TargetLevel v (display u Z t) h g p)
    (hq : TargetLevel v (display u Z t) h g q)
    (hr : TargetLevel v (display u Z t) h g r)
    {W' : Set J} (hw : ∀ k ∈ W, |τ k| < |t| → k ∈ W')
    {P : Set I} (hP : ∀ a ∈ P, a = p ∨ a = q ∨ a = r) :
    MarkedFrame v u τ E W' P := by
  classical
  obtain ⟨C,hC⟩ := hbox
  obtain ⟨L,hL,hclock⟩ := D.sparse _ ht
  obtain ⟨F,hF,hbad⟩ := forbidden_sets E L D.matching
  let F' := fun a => F a ∪ F r
  have hF' : ∀ a, (F' a).card ≤ L.card+L.card := fun a =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hF a) (hF r))
  have hs : ∀ i, (Fintype.card (Fin 6)+2)*(L.card+L.card) < (C i).card := by
    intro i
    rw [Fintype.card_fin,show (6+2)*(L.card+L.card) = 16*L.card by ring]
    exact_mod_cast hL.trans_le (hC i).1
  have hgeom := D.centers.geometry D.bounded (fun i => (hC i).2) hp hq
  let R := fun a b => ∃ k ∈ W', E a b k
  have hsr : ∀ ⦃a b⦄, R a b → R b a := by
    rintro a b ⟨k,hk,he⟩
    exact ⟨k,hk,hsym a b k he⟩
  have hfind : ∀ a b, a ≠ b → FrameWindow v u g t a b → b ∉ F a → R a b := by
    intro a b hab hf hf'
    have hs₀ := hf.smaller D.centers.scale.pos (abs_pos.mp (D.threshold.trans_lt ht))
    rcases hclock a b hab hs₀ with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
    · rw [D.at_edge hab he] at hs₀
      exact ⟨k,hw k hk hs₀,he⟩
    exact (hf' (hbad a b k hk he)).elim
  have hg : ∀ i j, i ≠ j → ∀ a ∈ C i, ∀ b ∈ C j, b ∉ F' a → R a b := by
    intro i j hij a ha b hb hF₀
    obtain ⟨hne,hf⟩ := hgeom.pairwise i j hij a ha b hb
    exact hfind a b hne hf (fun hm => hF₀ (Finset.mem_union.mpr (.inl hm)))
  obtain ⟨f,hf,hedge⟩ := select_anchors p q C F' _ R hsr hF' hs hg
  have hd : ∀ i j, i ≠ j → f i ≠ f j := fun i j hij =>
    (hgeom.pairwise i j hij _ (hf i).1 _ (hf j).1).1
  have hgen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      secTime v u (f i) (f j) ≠ secTime v u (f i) (f k) :=
    fun i j k hij hik hjk => hgeom.general i j k hij hik hjk
      _ (hf i).1 _ (hf j).1 _ (hf k).1
  refine ⟨Set.range f,
    ⟨f 0,Set.mem_range_self _,f 1,Set.mem_range_self _,hd 0 1 (by decide)⟩,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact hedge i j (fun h => hij (congrArg f h))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hij hik hjk
    exact hgen i j k (fun h => hij (congrArg f h)) (fun h => hik (congrArg f h))
      (fun h => hjk (congrArg f h))
  · intro a ha
    have h₀ : TargetLevel v (display u Z t) h g a ∧ ∀ i, f i ∉ F a := by
      rcases hP a ha with rfl | rfl | rfl
      · exact ⟨hp,fun i hm => (hf i).2.1 (Finset.mem_union.mpr (.inl hm))⟩
      · exact ⟨hq,fun i hm => (hf i).2.2 (Finset.mem_union.mpr (.inl hm))⟩
      · exact ⟨hr,fun i hm => (hf i).2.1 (Finset.mem_union.mpr (.inr hm))⟩
    obtain ⟨i,j,k,hij,hik,hjk,hop⟩ :=
      D.centers.opposite D.bounded (fun i => (hC i).2) h₀.1
    have hel : ∀ l, l = i ∨ l = j ∨ l = k →
        ∃ n ∈ W', E a (f l) n ∧ secTime v u a (f l) = τ n := by
      intro l hl
      obtain ⟨hne,hframe⟩ := hop l hl _ (hf l).1
      obtain ⟨n,hn,he⟩ := hfind _ _ hne hframe (h₀.2 l)
      exact ⟨n,hn,he,D.at_edge hne he⟩
    obtain ⟨x,hx,ex,sx⟩ := hel i (.inl rfl)
    obtain ⟨y,hy,ey,sy⟩ := hel j (.inr (.inl rfl))
    obtain ⟨z,hz,ez,sz⟩ := hel k (.inr (.inr rfl))
    by_cases hxy : τ x = τ y
    · refine ⟨f i,Set.mem_range_self _,f k,Set.mem_range_self _,x,hx,z,hz,ex,ez,?_⟩
      intro hxz
      exact hgen i j k hij hik hjk
        ((secTime_concurrent D.speeds (hd i j hij) (sx.trans (hxy.trans sy.symm))).trans
         (secTime_concurrent D.speeds (hd i k hik) (sx.trans (hxz.trans sz.symm))).symm)
    exact ⟨f i,Set.mem_range_self _,f j,Set.mem_range_self _,x,hx,y,hy,ex,ey,hxy⟩

theorem shorten_frame (hsym : ∀ i j k, E i j k → E j i k) :
    ∀ k ∈ W, M < |τ k| → ∃ p q, p ≠ q ∧ E p q k ∧
      MarkedFrame v u τ E {j | j ∈ W ∧ |τ j| < |τ k|} {p,q} := by
  intro k hk ht
  obtain ⟨p,q,hgap,he,hbox⟩ := D.meeting k hk ht
  have hne : p ≠ q := fun h => (sub_ne_zero.mp (abs_pos.mp (D.gap.trans_le hgap))) (congrArg v h)
  have ht₀ := abs_pos.mp (D.threshold.trans_lt ht)
  let Z := u p - τ k*v p
  have hp : TargetLevel v (display u Z (τ k)) h g p := by
    left
    apply (div_eq_iff ht₀).mpr
    unfold Z
    ring
  have hq : TargetLevel v (display u Z (τ k)) h g q := by
    left
    apply (div_eq_iff ht₀).mpr
    unfold Z
    linarith only [D.secant p q k he]
  refine ⟨p,q,hne,he,D.box_frame (W' := {j | j ∈ W ∧ |τ j| < |τ k|})
    (P := {p,q}) hsym ht hbox hp hq hp (fun _ h₁ h₂ => ⟨h₁,h₂⟩) ?_⟩
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  exact ha.imp_right Or.inl

theorem cover_frame (hsym : ∀ i j k, E i j k → E j i k) :
    ∀ p q r, MarkedFrame v u τ E W {p,q,r} := by
  intro p q r
  let s := fun a => |u a|/(g/16)
  let T := max (M+1) (max (s p) (max (s q) (s r)))
  have hM : M < T := lt_of_lt_of_le (by linarith : M < M+1) (le_max_left _ _)
  have hT := D.threshold.trans_lt hM
  have ht : M < |T| := by rwa [abs_of_pos hT]
  have hlev : ∀ a, s a ≤ T → TargetLevel v (display u (-h*T) T) h g a :=
    fun _ h => .inr (BoxSupply.centered_height D.centers.scale.pos hT h)
  have h₀ : max (s p) (max (s q) (s r)) ≤ T := le_max_right _ _
  have h₁ : max (s q) (s r) ≤ T := (le_max_right _ _).trans h₀
  refine D.box_frame hsym ht (D.centered T hM)
    (hlev p ((le_max_left _ _).trans h₀)) (hlev q ((le_max_left _ _).trans h₁))
    (hlev r ((le_max_right _ _).trans h₁)) (fun _ hw _ => hw) ?_
  intro a ha
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ha

end TangentSupply

end Lift30
