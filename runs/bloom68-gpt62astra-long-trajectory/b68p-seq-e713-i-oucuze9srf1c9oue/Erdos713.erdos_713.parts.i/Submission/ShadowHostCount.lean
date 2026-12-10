import Submission.ShadowHostPaths

/-! Aggregate channel count. Count pairs of safe wedges centered at their
common middle, rather than assuming that safety of one rotation implies
safety of another. All cardinalities below include isolated vertices. -/
namespace Shadow713.Host
open Finset Function SimpleGraph Support
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem transpose {A B : Type*} (s : Finset A) (t : Finset B) (R : A → B → Prop) :
    ∑ a ∈ s, (t.filter (R a)).card = ∑ b ∈ t, (s.filter fun a ↦ R a b).card := by
  simp only [card_filter]; rw [sum_comm]

theorem sum_fibres {A B : Type*} [Fintype A] [Fintype B] (S : A → Finset B) :
    ∑ a, (S a).card = ∑ b, (univ.filter fun a ↦ b ∈ S a).card := by
  convert transpose (univ : Finset A) univ (fun a b ↦ b ∈ S a) using 2 with a <;> congr 1 <;> ext <;> simp

def common {A B : Type*} [Fintype A] (S : A → Finset B) (q : B × B) :=
  univ.filter fun a ↦ q.1 ∈ S a ∧ q.2 ∈ S a

theorem sum_squares {A B : Type*} [Fintype A] [Fintype B] (S : A → Finset B) :
    ∑ a, (S a).card^2 = ∑ q, (common S q).card := by
  simpa [common,sq] using sum_fibres (fun a ↦ S a ×ˢ S a)

theorem point_cap {d : ℕ} (hd : ∀ v, deg G v ≤ d) (p : V) : (safeSet G p).card ≤ d^2 := by
  refine (card_le_card ?_).trans (Marked.ball₂_card hd p)
  intro x hx; obtain ⟨i,u,v⟩ := (mem_safeSet.mp hx).2.2.1
  exact Marked.mem_ball₂ u v

/-- Four loss terms for safe wedges: returns, triangle ends, hexagon ends,
and the retained safe wedges. The square-free condition controls the latter
three without a degree factor on the hexagon budget. -/
theorem wedges (sqf : SquareFree G) :
    ∑ z, (deg G z)^2 ≤ ∑ z, (safeSet G z).card + 2*(∑ z, deg G z) + (hexPairs G).card := by
  have h (q : V × V) : (common (nb G) q).card ≤ (if Safe G q.1 q.2 then 1 else 0) +
      (if q.1 = q.2 then deg G q.1 else 0) + (if G.Adj q.1 q.2 then 1 else 0) +
      (if HexPair G q.1 q.2 then 1 else 0) := by
    rcases q with ⟨a,b⟩; dsimp
    by_cases d : a = b
    · subst b; have he : common (nb G) (a,a) = nb G a := by ext; simp [common,adj_comm]
      rw [he,card_nb,if_pos rfl]; omega
    have atMost : (common (nb G) (a,b)).card ≤ 1 := by
      apply card_le_one_iff.mpr; intro i j hi hj
      simp [common] at hi hj; exact sqf d hi.1.symm hi.2.symm hj.1.symm hj.2.symm
    by_cases e : G.Adj a b; · simp only [if_pos e]; omega
    by_cases f : HexPair G a b; · simp only [if_pos f]; omega
    by_cases ne : (common (nb G) (a,b)).Nonempty
    · obtain ⟨i,hi⟩ := ne; simp [common] at hi
      rw [if_pos (show Safe G a b from ⟨d,e,⟨i,hi.1.symm,hi.2.symm⟩,f⟩)]; omega
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have hh := sum_le_sum (s := univ) (fun q _ ↦ h q)
  simp only [sum_add_distrib,← sum_squares,card_nb] at hh
  have he : ∑ q : V × V, (if q.1 = q.2 then deg G q.1 else 0) = ∑ a, deg G a := by
    rw [Fintype.sum_prod_type]; simp
  rw [he,← card_filter,← card_filter,← card_filter] at hh
  have hs : (univ.filter fun q : V × V ↦ Safe G q.1 q.2).card = ∑ a, (safeSet G a).card := by
    simp only [card_filter,safeSet,Fintype.sum_prod_type]
  rw [hs] at hh; change _ ≤ (_ + _ + (darts G).card + (hexPairs G).card) at hh
  rw [card_darts] at hh; omega

/-- Different-radial ordered entry pairs. The transposed relation is the
channel-middle relation, not unrestricted common-perp multiplicity. -/
def jets (G : SimpleGraph V) (p : V) := (safeSet G p ×ˢ safeSet G p).filter fun q ↦ spoke G p q.1 ≠ spoke G p q.2

theorem jet_iff (sqf : SquareFree G) {p a b : V} : (a,b) ∈ jets G p ↔ p ∈ centres G a b := by
  simp only [jets,centres,mem_filter,mem_product,mem_safeSet,mem_univ,true_and]
  constructor
  · rintro ⟨⟨u,v⟩,h⟩; exact ⟨fun e ↦ h (congrArg _ e),safe_swap u,safe_swap v,by rwa [← spoke_swap sqf u,← spoke_swap sqf v]⟩
  · rintro ⟨_,u,v,h⟩; exact ⟨⟨safe_swap u,safe_swap v⟩,by rwa [← spoke_swap sqf u,← spoke_swap sqf v]⟩

theorem jet_loss {d : ℕ} (hd : ∀ v, deg G v ≤ d) (p : V) :
    (safeSet G p).card^2 ≤ (jets G p).card + (safeSet G p).card*d := by
  let S := safeSet G p
  let E := (S ×ˢ S).filter fun q ↦ spoke G p q.1 = spoke G p q.2
  have hc : E.card ≤ S.card*d := by
    apply Marked.by_fibres E S Prod.fst _ (fun _ h ↦ (mem_product.mp (mem_filter.mp h).1).1)
    intro a _; apply le_trans _ (hd (spoke G p a))
    apply card_le_card_of_injOn (t := nb G (spoke G p a)) Prod.snd
    · rintro ⟨x,y⟩ hu; obtain ⟨h,hx⟩ := mem_filter.mp hu; subst a; obtain ⟨hxy,eq⟩ := mem_filter.mp h
      change spoke G p x = spoke G p y at eq
      apply mem_nb.mpr; change G.Adj (spoke G p x) y; rw [eq]
      exact (spoke_edges (mem_safeSet.mp (mem_product.mp hxy).2)).2.symm
    · intro u hu v hv he; exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he
  have he := card_filter_add_card_filter_not (s := S ×ˢ S) (fun q ↦ spoke G p q.1 = spoke G p q.2)
  change E.card + (jets G p).card = _ at he
  rw [card_product] at he; change S.card^2 ≤ _ + S.card*d; rw [sq]; omega

theorem transfer (sqf : SquareFree G) {d : ℕ} (hd : ∀ v, deg G v ≤ d) (R : Finset (V × V)) :
    ∑ p, (R.filter fun q ↦ q ∈ jets G p).card ≤ R.card*d := by
  have tr := transpose univ R (fun p q ↦ q ∈ jets G p)
  refine le_trans (le_of_eq ?_) (tr.le.trans ?_)
  · apply sum_congr rfl; intro a _; congr 1; ext; simp
  refine (sum_le_sum ?_).trans_eq (by simp : ∑ _q ∈ R, d = _)
  rintro ⟨a,b⟩ _; refine (card_le_card ?_).trans ((centres_cap sqf a b).trans (hd a))
  intro p h; simp only [mem_filter] at h; exact (jet_iff sqf).mp h.2

/-- Far channels as actual block entries on ambient labels. -/
def blockV (G : SimpleGraph V) (p b : V) := if Far G p b then safeSet G p ∩ safeSet G b else ∅
@[simp] theorem mem_blockV {p b z : V} : z ∈ blockV G p b ↔ Far G p b ∧ Safe G p z ∧ Safe G b z := by
  by_cases h : Far G p b <;> simp [blockV,h]

theorem block_image (p b : V) (bad : Point G p → Point G p → Prop) :
    ((trace G p bad).block b).image Subtype.val = blockV G p b := by
  ext z; constructor
  · rintro h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h; have ⟨f,s⟩ := mem_block.mp hx; exact mem_blockV.mpr ⟨f,x.property,s⟩
  · intro h; obtain ⟨f,u,v⟩ := mem_blockV.mp h; exact mem_image.mpr ⟨⟨z,u⟩,mem_block.mpr ⟨f,v⟩,rfl⟩

theorem block_card (p b : V) (bad : Point G p → Point G p → Prop) :
    ((trace G p bad).block b).card = (blockV G p b).card := by rw [← block_image p b bad,card_image_of_injective _ Subtype.val_injective]

theorem far_eq {p b : V} (f : Far G p b) : blockV G p b = centres G p b := by
  ext z; constructor
  · intro h; obtain ⟨_,u,v⟩ := mem_blockV.mp h; exact far_centre f u v
  · intro h; exact mem_blockV.mpr ⟨f,(from_centre h).2⟩

theorem close_card {d : ℕ} (hd : ∀ v, deg G v ≤ d) (a : V) :
    (univ.filter fun b ↦ ¬ Far G a b).card ≤ 1+d+d^2 := by
  have sub : (univ.filter fun b ↦ ¬Far G a b) ⊆ insert a (nb G a ∪ Marked.ball₂ G a) := by
    intro b hb; by_contra hn; simp only [mem_insert,mem_union,mem_nb,not_or] at hn
    exact (mem_filter.mp hb).2 ⟨Ne.symm hn.1,hn.2.1,fun ⟨h,x,y⟩ ↦ hn.2.2 (Marked.mem_ball₂ x y)⟩
  have h := (card_le_card sub).trans (card_insert_le ..); have h' := card_union_le (nb G a) (Marked.ball₂ G a)
  have := Marked.ball₂_card hd a; rw [card_nb] at h'; have := hd a; omega

theorem channel_mass (sqf : SquareFree G) {d : ℕ} (hd : ∀ v, deg G v ≤ d) :
    ∑ p, (safeSet G p).card^2 ≤ ∑ q : V × V, (blockV G q.1 q.2).card +
      Fintype.card V * (d^3 + (1+d+d^2)*d) := by
  have h₁ : ∑ p, (jets G p).card = ∑ q : V × V, (centres G q.1 q.2).card := by
    rw [sum_fibres]; apply sum_congr rfl; rintro ⟨a,b⟩ _; congr 1; ext p; simp [jet_iff sqf]
  have h₂ (a : V) : ∑ b, (centres G a b).card ≤ ∑ b, (blockV G a b).card + (1+d+d^2)*d := by
    have hh (b : V) : (centres G a b).card ≤ (blockV G a b).card + (if ¬Far G a b then d else 0) := by
      by_cases f : Far G a b; · simp [f,far_eq f]
      simp only [if_pos f]; exact Nat.le_add_left_of_le ((centres_cap sqf a b).trans (hd a))
    have he := sum_le_sum (s := univ) (fun b _ ↦ hh b)
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at he
    exact he.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (close_card hd a)) _)
  have h₃ := sum_le_sum (s := univ) (fun a _ ↦ h₂ a)
  have h₄ := sum_le_sum (s := univ) (fun p _ ↦ (jet_loss hd p).trans (Nat.add_le_add_left
    (show (safeSet G p).card*d ≤ d^3 from (Nat.mul_le_mul_right d (point_cap hd p)).trans_eq (by ring)) _))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h₃ h₄
  rw [h₁,Fintype.sum_prod_type] at h₄; rw [Fintype.sum_prod_type,Nat.mul_add]; linarith only [h₃,h₄]

end
end Shadow713.Host
