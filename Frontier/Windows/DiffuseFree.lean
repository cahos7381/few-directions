/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichForbidden

/-!
# Direction-sensitive inverse for mixed speed classes
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open Dilations
variable {A X P : Finset ℂ} {K L C B : ℕ} {d x y : ℂ} {G : Set ℂ}

/-- At most B points per viewpoint escape the tested directions, counting
the viewpoint itself. -/
def OpenRays (P : Finset ℂ) (G : Set ℂ) (B : ℕ) : Prop :=
  ∀ x ∈ P, (P.filter fun y => y=x ∨ code (y-x) ∉ G).card ≤ B

/-- Only the directions in G are required to avoid the listed ratios. -/
def RayFree (P : Finset ℂ) (G : Set ℂ) (V : Finset ℝ) : Prop :=
  ∀ a ∈ V, ∀ x ∈ P, ∀ y ∈ P, x ≠ y → code (y-x) ∈ G → combine (1-a) a (x,y) ∉ P

theorem OpenRays.mono (h : OpenRays P G B) (hs : A ⊆ P) : OpenRays A G B :=
  fun x hx => (card_le_card (filter_subset_filter _ hs)).trans (h x (hs hx))

theorem RayFree.mono {V : Finset ℝ} (h : RayFree P G V) (hs : A ⊆ P) : RayFree A G V :=
  fun a ha x hx y hy he hg hz => h a ha x (hs hx) y (hs hy) he hg (hs hz)

theorem OpenRays.pack (h : OpenRays A G B) :
    ∃ X ⊆ A, (X : Set ℂ).Pairwise (fun x y => code (x-y) ∈ G) ∧ A.card ≤ X.card*B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,Subset.refl _,by simp⟩
    let Z := A.filter fun y => y=x ∨ code (y-x) ∉ G
    have hz : Z ⊆ A := filter_subset ..
    have hx' : x ∈ Z := mem_filter.mpr ⟨hx,Or.inl rfl⟩
    have hs : A \ Z ⊂ A := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨x,hx,fun h' => (mem_sdiff.mp h').2 hx'⟩
    obtain ⟨X,hX,hg,hc⟩ := ih _ hs (h.mono hs.1)
    have hn : x ∉ X := fun h' => (mem_sdiff.mp (hX h')).2 hx'
    refine ⟨insert x X,insert_subset hx (hX.trans hs.1),?_,?_⟩
    · rw [coe_insert,Set.pairwise_insert]
      refine ⟨hg,fun y hy _ => ?_⟩
      have hv : code (y-x) ∈ G := by
        by_contra he
        exact (mem_sdiff.mp (hX hy)).2 (mem_filter.mpr ⟨hs.1 (hX hy),Or.inr he⟩)
      exact ⟨by rw [code_sub_swap]; exact hv,hv⟩
    rw [card_insert_of_notMem hn,add_mul,one_mul,←card_sdiff_add_card_eq_card hz]
    exact Nat.add_le_add hc (h x hx)

theorem OpenRays.collision (h : OpenRays A G B) (ha : A.Nonempty) (hk : (A-A).card ≤ K*A.card)
    (hn : (K^(L+1))^L*B < A.card) :
    ∃ d : ℂ, d ≠ 0 ∧ code d ∈ G ∧ ∀ j : ℕ, j < L → j • d ∈ A-A := by
  obtain ⟨X,hx,hg,hc⟩ := h.pack
  obtain ⟨b,hb⟩ := ha
  let U := (L+1) • A
  let f : (X × (Fin L → A)) → (Fin L → U) := fun p j =>
    ⟨(j.val • (p.1 : ℂ) + (L-j.val) • b) + (p.2 j : ℂ), by
      dsimp [U]
      rw [add_nsmul,one_smul]
      refine mem_add.mpr ⟨_,?_,_,(p.2 j).property,rfl⟩
      have h : j.val • A + (L-j.val) • A = L • A := by
        rw [← add_nsmul,Nat.add_sub_of_le j.isLt.le]
      rw [← h]
      exact mem_add.mpr ⟨_,nsmul_mem_nsmul (hx p.1.property),_,nsmul_mem_nsmul hb,rfl⟩⟩
  have ho : ¬Function.Injective f := by
    intro hf
    have ht := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at ht
    have hu : U.card ≤ K^(L+1)*A.card := by
      simpa [U] using LineBound.iterated ⟨b,hb⟩ hk (L+1) 0
    have hw := ht.trans (Nat.pow_le_pow_left hu L)
    rw [mul_pow] at hw
    exact hn.not_ge (hc.trans (Nat.mul_le_mul_right B
      (Nat.le_of_mul_le_mul_right hw (pow_pos (card_pos.mpr ⟨b,hb⟩) _))))
  rw [Function.Injective] at ho
  push Not at ho
  obtain ⟨⟨a,x⟩,⟨a',y⟩,he,hne⟩ := ho
  have eqn (j : Fin L) :
      j.val • (a : ℂ) + (L-j.val) • b + (x j : ℂ) =
      j.val • (a' : ℂ) + (L-j.val) • b + (y j : ℂ) :=
    congrArg Subtype.val (congrFun he j)
  have haa : (a : ℂ) ≠ a' := by
    intro e
    have h' : a=a' := Subtype.ext e
    subst a'
    exact hne (Prod.ext rfl (funext fun j => Subtype.ext (add_left_cancel (eqn j))))
  refine ⟨(a : ℂ)-(a' : ℂ),sub_ne_zero.mpr haa,hg a.property a'.property haa,?_⟩
  intro j hj
  let i : Fin L := ⟨j,hj⟩
  refine mem_sub.mpr ⟨_,(y i).property,_,(x i).property,?_⟩
  rw [nsmul_sub]
  change (y i : ℂ) - x i = i.val • (a : ℂ) - i.val • (a' : ℂ)
  linear_combination (norm:=abel) -eqn i

theorem RayFree.translate_bound (h : RayFree A G (ratios L)) (hd : d ≠ 0) (hg : code d ∈ G)
    (ht : ∀ j : ℕ, j < L → j • d ∈ A-A) :
    L*A.card ≤ 2*(2 • A - 1 • A).card := by
  let f : ℕ × ℂ → ℂ := fun p => p.1 • d + p.2
  have hf : ∀ p ∈ range L ×ˢ A, f p ∈ 2 • A - 1 • A := by
    intro p hp
    obtain ⟨hj,hx⟩ := mem_product.mp hp
    obtain ⟨y,hy,z,hz,he⟩ := mem_sub.mp (ht _ (mem_range.mp hj))
    rw [two_smul ℕ,one_smul]
    refine mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hy,_,hx,rfl⟩,_,hz,?_⟩
    dsimp [f]
    rw [←he]
    abel
  rw [←card_range L,←card_product]
  apply card_le_mul_card_image_of_maps_to hf
  intro w _
  let T := (range L ×ˢ A).filter fun p => f p=w
  have hr (p : ℕ × ℂ) (hp : p ∈ T) : p.1 ∈ range L ∧ p.2 ∈ A :=
    mem_product.mp (mem_filter.mp hp).1
  have he (p : ℕ × ℂ) (hp : p ∈ T) : p.2 = w - (p.1:ℝ) • d := by
    rw [Nat.cast_smul_eq_nsmul,←(mem_filter.mp hp).2]
    dsimp [f]
    abel
  have hi : Set.InjOn (fun p : ℕ × ℂ => (p.1:ℝ)) ↑T := by
    intro p hp q hq h'
    change (p.1:ℝ)=q.1 at h'
    exact Prod.ext (Nat.cast_injective (R:=ℝ) h') (by rw [he p hp,he q hq,h'])
  change T.card ≤ 2
  by_contra! hb
  obtain ⟨i,hi',j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hb
  have h₁ := hi.ne hi' hj hij
  have h₂ := hi.ne hi' hk hik
  have h₃ := hi.ne hj hk hjk
  let a := ((i.1:ℝ)-j.1)/((i.1:ℝ)-k.1)
  have hn : (i.1:ℝ)-k.1 ≠ 0 := sub_ne_zero.mpr h₂
  have ha : a ∈ ratios L := by
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(i.1,j.1,k.1),mem_product.mpr
      ⟨(hr _ hi').1,mem_product.mpr ⟨(hr _ hj).1,(hr _ hk).1⟩⟩,rfl⟩,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨div_ne_zero (sub_ne_zero.mpr h₁) hn,fun h' =>
      h₃ (sub_right_injective ((div_eq_one_iff_eq hn).mp h'))⟩
  have hu : i.2 ≠ k.2 := by
    intro h'
    rw [he i hi',he k hk] at h'
    exact h₂ (smul_left_injective ℝ hd (sub_right_injective h'))
  have ht' : combine (1-a) a (i.2,k.2) = j.2 := by
    dsimp only [combine]
    rw [he i hi',he j hj,he k hk,smul_sub,smul_sub,smul_smul,smul_smul]
    have hs : (1-a)*(i.1:ℝ)+a*k.1 = j.1 := by
      have hx : a*((i.1:ℝ)-k.1) = (i.1:ℝ)-j.1 := div_mul_cancel₀ _ hn
      linarith
    rw [sub_add_sub_comm,←add_smul,←add_smul,sub_add_cancel,one_smul,hs]
  have hd' : code (k.2-i.2) = code d := by
    apply (code_eq_iff (sub_ne_zero.mpr hu.symm) hd).mpr
    exact ⟨(i.1:ℝ)-k.1,by rw [he i hi',he k hk,sub_sub_sub_cancel_left,sub_smul]⟩
  exact h a ha _ (hr _ hi').2 _ (hr _ hk).2 hu (hd'.symm ▸ hg)
    (ht'.symm ▸ (hr _ hj).2)

theorem RayFree.small (h : RayFree A G (ratios (2*K^3+1))) (ho : OpenRays A G B)
    (hk : (A-A).card ≤ K*A.card) :
    A.card ≤ LineBound.threshold 2 K*B := by
  by_contra! hn
  have ha := card_pos.mp ((Nat.zero_le _).trans_lt hn)
  obtain ⟨d,hd,hg,he⟩ := ho.collision (L:=2*K^3+1) ha hk hn
  have ht := (h.translate_bound hd hg he).trans (Nat.mul_le_mul_left _ (LineBound.iterated ha hk 2 1))
  rw [← mul_assoc] at ht
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right ht (card_pos.mpr ha))

theorem RayFree.sparse (h : RayFree P G (tests C)) (ho : OpenRays P G B)
    (hn : LineBound.limit 2 C*B < P.card) : C*additive P < P.card^3 := by
  by_contra! he
  obtain ⟨Y,hy,hc,hd⟩ := Progressions.extract (Nat.zero_le _ |>.trans_lt hn) he
  apply hn.not_ge
  rw [LineBound.limit,mul_assoc]
  exact hc.trans (Nat.mul_le_mul_left _ ((h.mono hy).small (ho.mono hy) hd))

end Directions.BandGap.Lift.Rich
