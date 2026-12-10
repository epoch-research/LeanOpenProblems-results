import Submission.Light.PLRows
import Submission.Light.PLPositions

namespace PP.PL
open Filter Finset
noncomputable section
open Classical
local instance shortFunDecEq {α β : Type} : DecidableEq (α → β) := fun _ _ => propDecidable _

variable {T : Page} {i : Pin T} (W : Foot T i)

/-- Either direction of a genuine T edge. -/
def Touch (T : Page) (a b : Pos) := (a,b)∈T.edges ∨ (b,a)∈T.edges

private theorem bad_mem {V : Type} [Fintype V] {G : SimpleGraph V} {a b c : V} {B : ℕ}
    (hn : a≠c) (ha : G.Adj a b) (hb : G.Adj b c) (h : B<codeg G a c) : (a,b,c)∈badTwo G B :=
  mem_filter.mpr ⟨mem_univ _,hn,ha,hb,h⟩

structure TwoSlots (W : Foot T i) where
  a : W.dom
  b : W.dom
  c : W.dom
  ac : a≠c
  la : a.val∈W.leaves
  lc : c.val∈W.leaves
  free : b.val∉W.leaves
  ab : Touch T a.val b.val
  bc : Touch T b.val c.val
  all : ∀ x : W.dom, x=a ∨ x=b ∨ x=c
  length : W.f=2

private theorem projected_touch {h : T.lo<T.hi} {K : ℕ} {w : Host K} (q : Row T (Fin w.n)) (hq : q∈pages T h w)
    (a b : W.dom) (he : Touch T a b) : w.G.Adj (W.proj q a) (W.proj q b) := by
  have h₁ (x : W.dom) : W.proj q x=read h q x := by simp [Foot.proj,read,W.sub x.prop]
  rw [h₁,h₁]; rcases he with hl|hr
  · exact (mem_pages.mp hq).2.1 _ hl
  · exact ((mem_pages.mp hq).2.1 _ hr).symm

/-- Direct two-path test at the actual witness positions. The exceptional
family counts ordered triples, in the original host, once each. -/
theorem two_sieve (P : TwoSlots W) {h : T.lo<T.hi} {β : ℝ} (K q : ℕ) :
    ∀ᶠ w in regime β K, ∃ keep lost : Finset (W.dom→Fin w.n), (pages T h w).image W.proj ⊆ keep∪lost ∧
      W.Hits keep w.B ∧ q*lost.card≤w.n*w.d^W.f := by
  filter_upwards [eventually_error_nat β K q] with w herr
  let S := (pages T h w).image W.proj
  let keep := S.filter fun p => codeg w.G (p P.a) (p P.c)≤w.B
  let lost := S.filter fun p => w.B<codeg w.G (p P.a) (p P.c)
  have path (p) (hp : p∈S) : w.G.Adj (p P.a) (p P.b) ∧ w.G.Adj (p P.b) (p P.c) ∧ p P.a≠p P.c := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    refine ⟨projected_touch W f hf _ _ P.ab,projected_touch W f hf _ _ P.bc,?_⟩
    intro e; apply P.ac; apply Subtype.ext; apply (mem_pages.mp hf).1 (W.sub P.a.prop) (W.sub P.c.prop)
    simpa [read,Foot.proj,W.sub P.a.prop,W.sub P.c.prop] using e
  refine ⟨keep,lost,?_,?_,?_⟩
  · intro x hx; by_cases hl : codeg w.G (x P.a) (x P.c)≤w.B
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,Nat.lt_of_not_ge hl⟩)
  · intro p hp; obtain ⟨_,hlen⟩ := mem_filter.mp hp
    refine ⟨univ.filter (fun v => w.G.Adj (p P.a) v ∧ w.G.Adj (p P.c) v),hlen,?_⟩
    intro f hf same; obtain ⟨hab,hbc,_⟩ := path f (mem_filter.mp hf).1
    exact ⟨P.b,P.free,mem_filter.mpr ⟨mem_univ _,same P.a P.la ▸ hab,same P.c P.lc ▸ hbc.symm⟩⟩
  · rw [P.length]; apply le_trans _ herr; apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun p => (p P.a,p P.b,p P.c))
    · intro p hp; obtain ⟨h,hbad⟩ := mem_filter.mp hp; obtain ⟨hab,hbc,hac⟩ := path p h
      exact bad_mem hac hab hbc hbad
    · intro p _ r _ he; simp only [Prod.mk.injEq] at he; funext x
      rcases P.all x with eq|eq|eq <;> subst x <;> tauto

end
end PP.PL
