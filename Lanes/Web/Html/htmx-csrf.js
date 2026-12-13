
// Lanes: every htmx request that is not a GET carries the page's CSRF token, which
// `<Hx.Head csrf={…}/>` renders as `<meta name="csrf-token">`, in the header
// `Http.AuthScheme.csrfHeader` names by default. htmx sends requests to this origin only.
document.addEventListener('htmx:configRequest', function (event) {
  var meta = document.querySelector('meta[name="csrf-token"]');
  if (meta && event.detail.verb !== 'get') event.detail.headers['X-CSRF-Token'] = meta.content;
});
