import Lanes

/-! The blog's posts: values in the program, newest first. The site has no database, so a post is
added here. -/

namespace Site.Web

open Lanes

/-- A post of the blog. -/
structure Post where
  slug : Http.Slug
  title : String
  /-- The date as the page prints it: text, since a page only shows it, and `posts` is already in
  order. -/
  dateText : String
  summary : String
  paragraphs : List String

/-- Every post, newest first. -/
def posts : List Post :=
  [ { slug := ⟨"lorem-ipsum", by decide⟩
      title := "Lorem ipsum dolor sit amet"
      dateText := "12 March 2026"
      summary := "Consectetur adipiscing elit, sed do eiusmod tempor incididunt ut labore et dolore magna aliqua."
      paragraphs :=
        [ "Lorem ipsum dolor sit amet, consectetur adipiscing elit, sed do eiusmod tempor incididunt ut labore et dolore magna aliqua. Ut enim ad minim veniam, quis nostrud exercitation ullamco laboris nisi ut aliquip ex ea commodo consequat.",
          "Duis aute irure dolor in reprehenderit in voluptate velit esse cillum dolore eu fugiat nulla pariatur. Excepteur sint occaecat cupidatat non proident, sunt in culpa qui officia deserunt mollit anim id est laborum.",
          "Curabitur pretium tincidunt lacus. Nulla gravida orci a odio. Nullam varius, turpis et commodo pharetra, est eros bibendum elit, nec luctus magna felis sollicitudin mauris." ] },
    { slug := ⟨"sed-ut-perspiciatis", by decide⟩
      title := "Sed ut perspiciatis unde omnis"
      dateText := "27 February 2026"
      summary := "Iste natus error sit voluptatem accusantium doloremque laudantium, totam rem aperiam."
      paragraphs :=
        [ "Sed ut perspiciatis unde omnis iste natus error sit voluptatem accusantium doloremque laudantium, totam rem aperiam, eaque ipsa quae ab illo inventore veritatis et quasi architecto beatae vitae dicta sunt explicabo.",
          "Nemo enim ipsam voluptatem quia voluptas sit aspernatur aut odit aut fugit, sed quia consequuntur magni dolores eos qui ratione voluptatem sequi nesciunt.",
          "Neque porro quisquam est, qui dolorem ipsum quia dolor sit amet, consectetur, adipisci velit, sed quia non numquam eius modi tempora incidunt ut labore et dolore magnam aliquam quaerat voluptatem." ] },
    { slug := ⟨"at-vero-eos", by decide⟩
      title := "At vero eos et accusamus"
      dateText := "9 January 2026"
      summary := "Et iusto odio dignissimos ducimus qui blanditiis praesentium voluptatum deleniti atque corrupti."
      paragraphs :=
        [ "At vero eos et accusamus et iusto odio dignissimos ducimus qui blanditiis praesentium voluptatum deleniti atque corrupti quos dolores et quas molestias excepturi sint occaecati cupiditate non provident.",
          "Similique sunt in culpa qui officia deserunt mollitia animi, id est laborum et dolorum fuga. Et harum quidem rerum facilis est et expedita distinctio.",
          "Nam libero tempore, cum soluta nobis est eligendi optio cumque nihil impedit quo minus id quod maxime placeat facere possimus, omnis voluptas assumenda est, omnis dolor repellendus." ] } ]

end Site.Web
