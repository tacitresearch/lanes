
// Lanes, after htmx (`Hx.script`).
// htmx evaluates no attribute as script and runs no `<script>` of what it swaps in: templates
// refuse the attributes it would evaluate.
htmx.config.allowEval = false;
htmx.config.allowScriptTags = false;
// A `422` is a form answered with its errors: its body is swapped in like any other answer.
htmx.config.responseHandling.unshift({ code: '422', swap: true });
// Every htmx request that is not a GET carries the CSRF token in the header the sub-router reads
// it from. The token is the page's, which `<Hx.Head csrf={…}/>` renders as
// `<meta name="csrf-token">`, or else the field of the form the request comes from that the form's
// `data-lanes-csrf-field` names, or `csrf` in a form that names none, also when `hx-params` keeps
// that field out of a DELETE's URL. The header is the one the token's tag names (`data-header`,
// `data-lanes-csrf-header`), or else X-CSRF-Token: the sub-router's (`Http.CsrfNames`). htmx sends
// requests to this origin only.
document.addEventListener('htmx:configRequest', function (event) {
  if (event.detail.verb === 'get') return;
  var meta = document.querySelector('meta[name="csrf-token"]');
  var form = event.detail.elt.closest('form');
  var name = form && (form.getAttribute('data-lanes-csrf-field') || 'csrf');
  var field = name && form.elements.namedItem(name);
  var token = meta ? meta.content : field && field.value;
  var header = meta ? meta.getAttribute('data-header') : form && form.getAttribute('data-lanes-csrf-header');
  if (token) event.detail.headers[header || 'X-CSRF-Token'] = token;
});
