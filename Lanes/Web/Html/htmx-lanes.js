
// Lanes, after htmx (`Hx.script`).
// htmx evaluates no attribute as script: templates refuse the attributes it would evaluate.
htmx.config.allowEval = false;
// A `422` is a form answered with its errors: its body is swapped in like any other answer.
htmx.config.responseHandling.unshift({ code: '422', swap: true });
// Every htmx request that is not a GET carries the page's CSRF token, which `<Hx.Head csrf={…}/>`
// renders as `<meta name="csrf-token">`, in the header the sub-router reads it from.
// htmx sends requests to this origin only.
document.addEventListener('htmx:configRequest', function (event) {
  var meta = document.querySelector('meta[name="csrf-token"]');
  if (meta && event.detail.verb !== 'get') {
    event.detail.headers[meta.getAttribute('data-header') || 'X-CSRF-Token'] = meta.content;
  }
});
