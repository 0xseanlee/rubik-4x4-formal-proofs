import Rubik4x4.CubeModel
namespace Rubik4x4

def centrePlaces : Array Place := #[⟨5, by omega⟩, ⟨6, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨85, by omega⟩, ⟨86, by omega⟩, ⟨89, by omega⟩, ⟨90, by omega⟩, ⟨33, by omega⟩, ⟨34, by omega⟩, ⟨49, by omega⟩, ⟨50, by omega⟩, ⟨45, by omega⟩, ⟨46, by omega⟩, ⟨61, by omega⟩, ⟨62, by omega⟩, ⟨38, by omega⟩, ⟨40, by omega⟩, ⟨54, by omega⟩, ⟨56, by omega⟩, ⟨39, by omega⟩, ⟨41, by omega⟩, ⟨55, by omega⟩, ⟨57, by omega⟩]
def wingRepPlaces : Array Place := #[⟨1, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨14, by omega⟩, ⟨18, by omega⟩, ⟨22, by omega⟩, ⟨25, by omega⟩, ⟨29, by omega⟩, ⟨32, by omega⟩, ⟨37, by omega⟩, ⟨42, by omega⟩, ⟨47, by omega⟩, ⟨51, by omega⟩, ⟨52, by omega⟩, ⟨59, by omega⟩, ⟨60, by omega⟩, ⟨65, by omega⟩, ⟨71, by omega⟩, ⟨72, by omega⟩, ⟨78, by omega⟩, ⟨82, by omega⟩, ⟨84, by omega⟩, ⟨91, by omega⟩, ⟨93, by omega⟩]

abbrev AncStep := Fin 9 × Fin 3
def ancGen (m : Fin 9) : Perm := layerTurn ⟨m.val / 3, by omega⟩ ⟨m.val % 3 + 1, by omega⟩
def evalAncWord : List AncStep → Perm
  | [] => Perm.id
  | (m, k) :: rest => (evalAncWord rest).comp ((ancGen m).pow (k.val + 1))
-- Note: let's match Python's left-to-right eval_anc directly:
def evalAncL : List AncStep → Perm := fun w => w.foldl (fun acc (m, k) => acc.comp ((ancGen m).pow (k.val + 1))) Perm.id
def invAncL (w : List AncStep) : List AncStep := w.reverse.map fun (m, k) => (m, ⟨(2 - k.val), by omega⟩)

def pureCent3Word : List AncStep := [(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩)]
def pureWing3Word : List AncStep := [(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩)]
def centConjWords : Array (List AncStep) := #[
  [(⟨7, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩)],
  [(⟨7, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩)],
  [(⟨3, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨7, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩)],
  [(⟨3, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩)],
  [(⟨7, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩)],
  [(⟨3, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
  [(⟨7, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩)],
  [(⟨7, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨3, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨7, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩)],
  [(⟨7, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
  [(⟨7, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩)],
  [(⟨7, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨8, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩)],
  [(⟨4, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
]
def wingConjWords : Array (List AncStep) := #[
  [(⟨6, by omega⟩, ⟨2, by omega⟩), (⟨4, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
  [(⟨6, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨7, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
  [(⟨7, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
  [(⟨8, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨8, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨8, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨6, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)],
  [(⟨7, by omega⟩, ⟨0, by omega⟩), (⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨0, by omega⟩), (⟨7, by omega⟩, ⟨2, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)],
  [(⟨6, by omega⟩, ⟨0, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨8, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩), (⟨5, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨2, by omega⟩)],
]
end Rubik4x4
